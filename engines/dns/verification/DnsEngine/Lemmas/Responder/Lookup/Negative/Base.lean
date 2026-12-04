import DnsEngine.Lemmas.Responder.Lookup.Done

/-! # Wildcard and negative answers of the zone lookup

The parts of `ContentOk`'s zone rules that answer a name the zone does not
hold: the wildcard that synthesizes it (RFC 1034 4.3.2 step 3c, 4.3.3, RFC
4592 2.2.1, 3.3.1), NXDOMAIN with AA when no wildcard covers it (RFC 1034
4.3.2 step 3c, RFC 2308 2.1), and the zone's SOA with the negative TTL in the
authority section of NXDOMAIN and NODATA answers (RFC 2308 3, 5).

* `rowFlat_unique`, `built_unique`: the rows of a reply stand for one list
  of RRs.
* `AbsentRules`: the second conjunct of `Dns.ZoneWildcardRules` for one name;
  it carries over to every name DNS compares equal (`absentRules_congr`).
* `WildcardSource` is unique (`wildcardSource_unique`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt

namespace DnsResponderLookupNegative

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-! ## The rows stand for one list of RRs -/

/-- A row written in full in the staged octets stands for one RR: its
fields are the row's, its owner and RDATA the ones the octets decode to
(RFC 1035 3.1, 4.1.3). -/
theorem rowFlat_unique {P : List Std.U8} {r : fictionet_proto_dns.dns_message.Record} {x x' : Dns.RR}
    (h : RowFlat P r x) (h' : RowFlat P r x') : x = x' := by
  have ht := h.type_eq; have hc := h.class_eq; have hl := h.ttl_eq
  have hne := h.name_end; have hna := h.name_at; have hde := h.data_end
  have hda := h.data_at; have hv := h.name_valid; have hf := h.rdata_fits
  have ht' := h'.type_eq; have hc' := h'.class_eq; have hl' := h'.ttl_eq
  have hne' := h'.name_end; have hna' := h'.name_at; have hde' := h'.data_end
  have hda' := h'.data_at; have hv' := h'.name_valid; have hf' := h'.rdata_fits
  have et : x.type = x'.type := Fin.ext (ht.trans ht'.symm)
  have ec : x.rclass = x'.rclass := Fin.ext (hc.trans hc'.symm)
  have el : x.ttlRaw = x'.ttlRaw := Fin.ext (hl.trans hl'.symm)
  have en : x.name = x'.name := by
    obtain ⟨t1, e1⟩ := Dns.Wire.decodeName_flat (wireOf P) [] hv hna
      (limit := r.name.wire.end.val) (by omega)
    obtain ⟨t2, e2⟩ := Dns.Wire.decodeName_flat (wireOf P) [] hv' hna'
      (limit := r.name.wire.end.val) (by omega)
    have := e1.symm.trans e2
    simp only [Except.ok.injEq, Prod.mk.injEq] at this
    exact this.1
  have ed : x.rdata = x'.rdata := by
    rw [← et, ← ec] at hf'
    have hlen : (Dns.flatRData x'.rdata).length = (Dns.flatRData x.rdata).length := by omega
    obtain ⟨t1, e1⟩ := Dns.Wire.decodeRData_enc (wireOf P) false [] _ x.rdata hf hda
    obtain ⟨t2, e2⟩ := Dns.Wire.decodeRData_enc (wireOf P) false [] _ x'.rdata hf' hda'
    rw [hlen] at e2
    have := e1.symm.trans e2
    simp only [Except.ok.injEq, Prod.mk.injEq] at this
    exact this.1
  cases x; cases x'
  simp only at et ec el en ed
  subst et ec el en ed
  rfl

theorem forall₂_unique {α β : Type} {R : α → β → Prop} (hR : ∀ a b b', R a b → R a b' → b = b') :
    ∀ {l : List α} {m m' : List β}, List.Forall₂ R l m → List.Forall₂ R l m' → m = m' := by
  intro l
  induction l with
  | nil => intro m m' h h'; cases h; cases h'; rfl
  | cons a l ih =>
    intro m m' h h'
    cases h with
    | cons hb hl =>
      cases h' with
      | cons hb' hl' => rw [hR _ _ _ hb hb', ih hl hl']

/-- The rows of a reply stand for one list of RRs per section. -/
theorem built_unique {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L L' : Secs} (h : Built MI s rp L) (h' : Built MI s rp L') : L = L' := by
  obtain ⟨st, rows, _hba⟩ := h
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have fA := _hba.answers_flat; have fN := _hba.authorities_flat
  have fG := _hba.glue_flat; have fE := _hba.extra_flat
  obtain ⟨st', rows', _hba⟩ := h'
  have hst' := _hba.stage_ref; have hrows' := _hba.sections_ref; have fA' := _hba.answers_flat; have fN' := _hba.authorities_flat
  have fG' := _hba.glue_flat; have fE' := _hba.extra_flat
  rw [hst, ok.injEq] at hst'; subst hst'
  rw [hrows, ok.injEq] at hrows'; subst hrows'
  have hu : ∀ a b b', RowFlat (st.val.take rp.staged.val) a b →
      RowFlat (st.val.take rp.staged.val) a b' → b = b' := fun _ _ _ => rowFlat_unique
  obtain ⟨an, ns, gl, ex⟩ := L
  obtain ⟨an', ns', gl', ex'⟩ := L'
  simp only at fA fN fG fE fA' fN' fG' fE'
  rw [forall₂_unique hu fA fA', forall₂_unique hu fN fN', forall₂_unique hu fG fG',
    forall₂_unique hu fE fE']

/-! ## Names compared as DNS compares them -/

theorem eqv_drop {n n' : Dns.Name} (h : Dns.Name.Equiv n n') (k : Nat) :
    Dns.Name.Equiv (n.drop k) (n'.drop k) := by
  unfold Dns.Name.Equiv Dns.Name.canon at *
  rw [List.map_drop, List.map_drop, h]

theorem eqv_cons {n n' : Dns.Name} (h : Dns.Name.Equiv n n') (l : Dns.Label) :
    Dns.Name.Equiv (l :: n) (l :: n') := by
  unfold Dns.Name.Equiv Dns.Name.canon at *
  simp only [List.map_cons, h]

theorem nameExists_congr {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {n n' : Dns.Name}
    (h : Dns.Name.Equiv n n') (hx : z.NameExists cls cfg n) : z.NameExists cls cfg n' := by
  obtain ⟨r, hr, hc, _hr23⟩ := hx; obtain ⟨ho, hb⟩ := _hr23
  exact ⟨r, hr, hc, ⟨ho, DnsResponderStore.below_congr (DnsResponderStore.eqv_refl _) h hb⟩⟩

theorem contains_congr {z : Dns.Zone} {n n' : Dns.Name} (h : Dns.Name.Equiv n n') (hx : z.Contains n) :
    z.Contains n' := by
  obtain ⟨ho, hc⟩ := hx
  refine ⟨DnsResponderStore.below_congr h (DnsResponderStore.eqv_refl _) ho, fun c hcm hb => ?_⟩
  exact hc c hcm (DnsResponderStore.below_congr (DnsResponderStore.eqv_symm h)
    (DnsResponderStore.eqv_refl _) hb)

theorem dnameMatch_congr {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {n n' : Dns.Name}
    (h : Dns.Name.Equiv n n') (hx : z.DnameMatch cls cfg n) : z.DnameMatch cls cfg n' := by
  obtain ⟨d, hd, hc, _hr22⟩ := hx; obtain ⟨ht, ho, hb, hne⟩ := _hr22
  exact ⟨d, hd, hc, ⟨ht, ho, DnsResponderStore.below_congr h (DnsResponderStore.eqv_refl _) hb, fun he => hne (DnsResponderStore.eqv_trans h he)⟩⟩

theorem equiv_length {n n' : Dns.Name} (h : Dns.Name.Equiv n n') : n.length = n'.length := by
  have := congrArg List.length h
  simpa [Dns.Name.canon] using this

/-- A wildcard source of a name is one of every name DNS compares equal to
it, with the same labels after the `*`, compared as DNS compares them. -/
theorem wildcardSource_congr {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {n n' src : Dns.Name}
    (h : Dns.Name.Equiv n n') (hw : Dns.WildcardSource z cls cfg n src) :
    ∃ src', Dns.WildcardSource z cls cfg n' src' ∧ Dns.Name.Equiv src src' := by
  obtain ⟨hcn, hnx, k, _hr20⟩ := hw; obtain ⟨hk0, hkl, hex, _hr21⟩ := _hr20
  obtain ⟨hnot, rfl, hsrc⟩ := _hr21
  have hd := eqv_drop h k
  have hs : Dns.Name.Equiv (Dns.wildcardLabel :: n.drop k) (Dns.wildcardLabel :: n'.drop k) :=
    eqv_cons hd _
  refine ⟨Dns.wildcardLabel :: n'.drop k, ⟨contains_congr h hcn, fun hx => hnx (nameExists_congr (DnsResponderStore.eqv_symm h) hx), k, ⟨hk0, by rw [← equiv_length h]; exact hkl, nameExists_congr hd hex, ⟨fun j hj hjk hx => hnot j hj hjk
      (nameExists_congr (DnsResponderStore.eqv_symm (eqv_drop h j)) hx), rfl, nameExists_congr hs hsrc⟩⟩⟩, hs⟩

/-- RFC 4592 2.2.1: a name has one closest encloser, so one wildcard source. -/
theorem wildcardSource_unique {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {n s1 s2 : Dns.Name}
    (h1 : Dns.WildcardSource z cls cfg n s1) (h2 : Dns.WildcardSource z cls cfg n s2) : s1 = s2 := by
  obtain ⟨_, _, k1, _hr18⟩ := h1; obtain ⟨hk1, _, hex1, _hr19⟩ := _hr18; obtain ⟨hnot1, rfl, -⟩ := _hr19
  obtain ⟨_, _, k2, _hr16⟩ := h2; obtain ⟨hk2, _, hex2, _hr17⟩ := _hr16; obtain ⟨hnot2, rfl, -⟩ := _hr17
  rcases Nat.lt_trichotomy k1 k2 with hlt | heq | hgt
  · exact absurd hex1 (hnot2 k1 hk1 hlt)
  · rw [heq]
  · exact absurd hex2 (hnot1 k2 hk2 hgt)

theorem sameRR_rename {x a : Dns.RR} {n n' : Dns.Name} (h : Dns.SameRR x { a with «name» := n })
    (he : Dns.Name.Equiv n n') : Dns.SameRR x { a with «name» := n' } := by
  obtain ⟨⟨h1, h2, h3, ⟨h4, h5⟩⟩, h6⟩ := h
  exact ⟨⟨DnsResponderStore.eqv_trans h1 he, h2, h3, ⟨h4, h5⟩⟩, h6⟩

/-- The second conjunct of `Dns.ZoneWildcardRules` for the name `n` reached
from the question `qn`: when `n` does not exist in zone `z` and no DNAME of
`z` is above it, the wildcard that covers it answers (RFC 1034 4.3.2 step
3c, 4.3.3, RFC 4592 3.3.1) and NXDOMAIN is not given, the wildcard's CNAME
is synthesized even with NXDOMAIN, and with no wildcard the answer is an
authoritative NXDOMAIN (RFC 2308 2.1, RFC 6604 3). -/
def AbsentRules (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR) (qn : Dns.Question)
    (full : Dns.Message) (n : Dns.Name) : Prop :=
  ¬ z.NameExists cls configured n → ¬ z.DnameMatch cls configured n →
    ((∃ src, Dns.WildcardSource z cls configured n src ∧
        (qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
          (¬ ∃ c ∈ configured, c.rclass = cls ∧ Dns.Name.Equiv c.name src ∧
            c.type.val = Dns.RRType.cname) ∨
          Dns.BesideCnameAnswers cls configured qn.qtype.val src)) →
      full.rcode ≠ Dns.Rcode.nxDomain) ∧
    (∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.noError →
      ∀ a ∈ configured, a.rclass = cls → Dns.Name.Equiv a.name src →
        (Dns.QuestionSelectsType qn.qtype.val a.type.val ∨ a.type.val = Dns.RRType.cname) →
        (a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers cls configured qn.qtype.val src) →
        ∃ x ∈ full.answer, Dns.SameRR x { a with «name» := n }) ∧
    (∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.noError →
      Dns.BesideCnameAnswers cls configured qn.qtype.val src →
      ∀ x ∈ full.answer, x.rclass = cls → Dns.Name.Equiv x.name n → x.type.val ≠ Dns.RRType.cname) ∧
    (∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.nxDomain →
      qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
      ∀ c ∈ configured, c.rclass = cls → Dns.Name.Equiv c.name src →
        c.type.val = Dns.RRType.cname →
        ∃ x ∈ full.answer, Dns.SameRR x { c with «name» := n }) ∧
    ((¬ ∃ src, Dns.WildcardSource z cls configured n src) →
      full.rcode = Dns.Rcode.nxDomain ∧ full.header.aa = true)

/-- A QTYPE that may be beside a CNAME selects only its own TYPE. -/
theorem beside_selects {qt t : Nat} (hb : Dns.BesideCnameType qt) (hs : Dns.QuestionSelectsType qt t) :
    t = qt := by
  simp only [Dns.BesideCnameType] at hb
  simp only [Dns.QuestionSelectsType, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.mb,
    Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.maila, Dns.RRType.md, Dns.RRType.mf] at hs
  omega

/-- A QTYPE that may be beside a CNAME is neither CNAME nor ANY. -/
theorem beside_ne {qt : Nat} (hb : Dns.BesideCnameType qt) :
    qt ≠ Dns.RRType.cname ∧ qt ≠ Dns.RRType.any := by
  simp only [Dns.BesideCnameType] at hb
  simp only [Dns.RRType.cname, Dns.RRType.any]
  omega

/-- `Dns.BesideCnameAnswers` carries over to every name DNS compares equal. -/
theorem beside_congr {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {qt : Nat} {a b : Dns.Name}
    (h : Dns.Name.Equiv a b) (hb : Dns.BesideCnameAnswers cls cfg qt a) : Dns.BesideCnameAnswers cls cfg qt b := by
  obtain ⟨ht, r, hr, _hr15⟩ := hb; obtain ⟨hc, hn, hrt⟩ := _hr15
  exact ⟨ht, r, hr, ⟨hc, DnsResponderStore.eqv_trans hn h, hrt⟩⟩

/-- `AbsentRules` carries over to every name DNS compares equal. -/
theorem absentRules_congr {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {qn : Dns.Question}
    {full : Dns.Message} {n n' : Dns.Name} (he : Dns.Name.Equiv n n') (h : AbsentRules z cls cfg qn full n) :
    AbsentRules z cls cfg qn full n' := by
  have he' := DnsResponderStore.eqv_symm he
  intro hx hd
  obtain ⟨h1, h2, hb3, _hr14⟩ := h (fun h => hx (nameExists_congr he h)) (fun h => hd (dnameMatch_congr he h))
  obtain ⟨h3, h4⟩ := _hr14
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · rintro ⟨src', hw', hc⟩
    obtain ⟨src, hw, hs⟩ := wildcardSource_congr he' hw'
    refine h1 ⟨src, hw, ?_⟩
    rcases hc with hc | hc | hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · refine Or.inr (Or.inr (Or.inl fun ⟨c, hcm, hcc, ⟨hcn, hct⟩⟩ => hc ⟨c, hcm, hcc, ⟨?_, hct⟩⟩))
      exact DnsResponderStore.eqv_trans hcn (DnsResponderStore.eqv_symm hs)
    · exact Or.inr (Or.inr (Or.inr (beside_congr hs hc)))
  · intro src' hw' hr a ha hac han hat hnb
    obtain ⟨src, hw, hs⟩ := wildcardSource_congr he' hw'
    obtain ⟨x, hx, hsx⟩ := h2 src hw hr a ha hac (DnsResponderStore.eqv_trans han hs) hat
      (fun h5 hB => hnb h5 (beside_congr (DnsResponderStore.eqv_symm hs) hB))
    exact ⟨x, hx, sameRR_rename hsx he⟩
  · intro src' hw' hr hB x hx hxc hxn
    obtain ⟨src, hw, hs⟩ := wildcardSource_congr he' hw'
    exact hb3 src hw hr (beside_congr hs hB) x hx hxc (DnsResponderStore.eqv_trans hxn he')
  · intro src' hw' hr hq1 hq2 c hc hcc hcn hct
    obtain ⟨src, hw, hs⟩ := wildcardSource_congr he' hw'
    obtain ⟨x, hx, hsx⟩ := h3 src hw hr hq1 hq2 c hc hcc (DnsResponderStore.eqv_trans hcn hs) hct
    exact ⟨x, hx, sameRR_rename hsx he⟩
  · intro hno
    exact h4 fun ⟨src, hw⟩ => by
      obtain ⟨src', hw', -⟩ := wildcardSource_congr he hw
      exact hno ⟨src', hw'⟩

/-- `Dns.ZoneWildcardRules`' second conjunct for zone `z` holds when every
name reached from the question is one DNS compares equal to a name in `vs`
and `AbsentRules` holds for every name of `vs` in `z`. -/
theorem absent_of_names {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {q full : Dns.Message}
    (vs : List Dns.Name)
    (hclose : ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n →
      ∃ v ∈ vs, Dns.Name.Equiv v n)
    (hv : ∀ qn ∈ q.question, qn.qclass = cls → ∀ v ∈ vs, z.Contains v → AbsentRules z cls cfg qn full v) :
    ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n → z.Contains n →
      AbsentRules z cls cfg qn full n := by
  intro qn hq hc n hn hz
  obtain ⟨v, hvm, he⟩ := hclose qn hq hc n hn
  exact absentRules_congr he (hv qn hq hc v hvm (contains_congr (DnsResponderStore.eqv_symm he) hz))

/-! ## `name_exists` -/

/-- `name_exists`: false exactly when no row of zone `z` is owned by the name
or a name below it. -/
theorem name_exists_spec (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : DnsResponderStore.StoreGoodW MI w config s) (z : Usize) (x : Slice U8) (a : Usize)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ b, responder.store.Server.name_exists MI s z x a = ok b ∧
      (b = false ↔ ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = z → ¬ Dns.Name.AtOrBelow y.name n) := by
  obtain ⟨b, hb, hiff⟩ := DnsResponderStore.scan_gen s.records_len.val
    (responder.store.Server.name_exists_loop MI s z x a) false
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ Dns.Name.AtOrBelow y.name n)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := DnsResponderStore.row_view MI hlaw hg i hi
      obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
      have hf := responder.store.Server.name_exists_loop.eq_1 MI s z x a i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      obtain ⟨i1, hi1, hnext⟩ := DnsResponderStore.next_ok
        (responder.store.Server.name_exists_loop MI s z x a) i (DnsResponderStore.records_room hi)
      split at hf
      · rename_i hz
        obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_below_rfc oc x _ a y.name n _ _ hy.owner.1 hv
          (DnsResponderStore.drop_of_nameAt oc hov hy.owner) hx
        simp only [hoc, hc, bind_ok] at hf
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', ⟨-, he⟩⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hcv.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          exact ⟨⟨hil, y, hy.rr, ⟨hz, hcv.mp rfl⟩⟩, true, hf, by simp⟩
      · rename_i hz
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, ⟨hz', -⟩⟩
        exact hz hz')
    (by
      intro i hi
      have hf := responder.store.Server.name_exists_loop.eq_1 MI s z x a i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨b, hb, ?_⟩
  rw [hiff]
  constructor
  · intro hall j hj y hy hz he
    exact hall j (by simp) (DnsResponderStore.lt_records MI hg hj) ⟨hj, y, hy, ⟨hz, he⟩⟩
  · rintro hall j - hj ⟨h, y, hy, ⟨hz, he⟩⟩
    exact hall j h y hy hz he

/-- The rules every RR of a held zone meets: its class and its owner at or
below the origin. -/
theorem zone_rr_facts (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (p : Nat)
    (hp : p < (zoneRows MI s).length) :
    ∀ r ∈ (zoneOf MI s p (zoneRows MI s)[p]).2.2, r.rclass = (zoneOf MI s p (zoneRows MI s)[p]).2.1 ∧
      Dns.Name.AtOrBelow r.name (zoneOf MI s p (zoneRows MI s)[p]).1.origin :=
  (hg.zones _ (DnsResponderStore.zoneOf_mem MI s p hp)).in_zone

/-- RFC 1034 4.3.3, RFC 4592 2.2.2: the name exists in held zone `p` exactly
when a record row of `p` is owned by it or by a name below it. -/
theorem nameExists_iff (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (p : Nat)
    (hp : p < (zoneRows MI s).length) (n : Dns.Name) :
    (zoneOf MI s p (zoneRows MI s)[p]).1.NameExists (zoneOf MI s p (zoneRows MI s)[p]).2.1
        (zoneOf MI s p (zoneRows MI s)[p]).2.2 n ↔
      ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
        ((recordRows MI s)[j]'hj).zone.val = p ∧ Dns.Name.AtOrBelow y.name n := by
  have hf := zone_rr_facts MI hg p hp
  constructor
  · rintro ⟨r, hr, -, ⟨-, hb⟩⟩
    obtain ⟨j, hj, hz, hy⟩ := (DnsResponderStore.mem_zoneRRs MI s p r).mp hr
    exact ⟨j, hj, r, ⟨hy, hz, hb⟩⟩
  · rintro ⟨j, hj, y, ⟨hy, hz, hb⟩⟩
    have hm : y ∈ (zoneOf MI s p (zoneRows MI s)[p]).2.2 :=
      (DnsResponderStore.mem_zoneRRs MI s p y).mpr ⟨j, hj, hz, hy⟩
    exact ⟨y, hm, (hf y hm).1, ⟨(hf y hm).2, hb⟩⟩

/-! ## `best_zone` -/

theorem usize_succ (i : Usize) (h : i.val + 1 ≤ Usize.max) : ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
  obtain ⟨i1, hi1, -⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨i1, hi1, DnsResponderLookupFrame.add_one_val hi1⟩

/-- The origin of held zone `q`, as the spec reads it, is a name in line in
the octets. -/
theorem origin_at (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (q : Nat)
    (hq : q < (zoneRows MI s).length) :
    DnsResponderStore.NameAt (octetsOf MI s) s.octets_len.val ((zoneRows MI s)[q]'hq).origin.val
      ((zoneRows MI s)[q]'hq).origin_len.val (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin := by
  obtain ⟨m, hm⟩ := (hg.zoneRowsOk q hq).origin
  have e : (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin = m := by
    simp only [zoneOf, DnsResponderStore.nameAt_of hm, Option.getD_some]
  rw [e]; exact hm

/-- `best_zone` picks held zone `p` when `p` is of the class, its origin is
at or above the name, and every other zone of the class with its origin at
or above the name has fewer labels: the closest zone (RFC 1034 4.3.2 step
2). -/
theorem best_zone_eq (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (x : Slice U8) (a : Usize) (n : Dns.Name)
    (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (cls : U16) (p : Nat) (hp : p < (zoneRows MI s).length) (hcls : ((zoneRows MI s)[p]'hp).class = cls)
    (hbp : Dns.Name.AtOrBelow n (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin)
    (hcl : ∀ q (hq : q < (zoneRows MI s).length), q ≠ p → ((zoneRows MI s)[q]'hq).class = cls →
      Dns.Name.AtOrBelow n (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin →
      (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin.length <
        (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin.length) :
    ∃ b : Usize, responder.store.Server.best_zone MI s x a cls = ok (some b) ∧ b.val = p := by
  have hgw := hg.toW MI none
  have hzl := DnsResponderStore.zoneRows_length MI hgw
  obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
  -- what one zone row gives: `below` and `labels` on its origin
  have hrow : ∀ q (hq : q < (zoneRows MI s).length), ∃ c lab,
      zones.below x a oc ((zoneRows MI s)[q]'hq).origin = ok c ∧
      (c = true ↔ Dns.Name.AtOrBelow n (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin) ∧
      zones.labels oc ((zoneRows MI s)[q]'hq).origin = ok lab ∧
      lab.val = (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin.length := by
    intro q hq
    have hm := origin_at MI hg q hq
    have hd := DnsResponderStore.drop_of_nameAt oc hov hm
    obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n _ rest _ hv hm.1 hx hd
    obtain ⟨lab, hlab, hlabv⟩ := DnsEngineNames.zones_labels_rfc oc _ _ _ hm.1 hd
    exact ⟨c, lab, hc, ⟨hcv, hlab, hlabv⟩⟩
  suffices H : ∀ k (best : Option Usize) (bl i : Usize), s.zones_len.val - i.val ≤ k →
      (i.val ≤ p → best = none ∨ ∃ q, best = some q ∧
        bl.val < (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin.length) →
      (p < i.val → ∃ b, best = some b ∧ b.val = p ∧
        bl.val = (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin.length) →
      ∃ b : Usize, responder.store.Server.best_zone_loop MI s x a cls best bl i = ok (some b) ∧ b.val = p by
    exact H _ none 0#usize 0#usize le_rfl (fun _ => Or.inl rfl) (fun h => absurd h (by simp))
  intro k
  induction k with
  | zero =>
    intro best bl i hk h1 h2
    rw [responder.store.Server.best_zone_loop]
    have : ¬ i < s.zones_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte]
    obtain ⟨b, rfl, hb, -⟩ := h2 (by omega)
    exact ⟨b, rfl, hb⟩
  | succ k ih =>
    intro best bl i hk h1 h2
    rw [responder.store.Server.best_zone_loop]
    by_cases hlt : i < s.zones_len
    swap
    · simp only [hlt, ↓reduceIte]
      have : p < i.val := by
        have : ¬ i.val < s.zones_len.val := by simpa using hlt
        omega
      obtain ⟨b, rfl, hb, -⟩ := h2 this
      exact ⟨b, rfl, hb⟩
    have hi : i.val < s.zones_len.val := by simpa using hlt
    obtain ⟨hil, hzr⟩ := DnsResponderStore.zone_view MI hlaw hgw i hi
    obtain ⟨i1, hi1, hi1v⟩ := usize_succ i (by scalar_tac)
    have hk1 : s.zones_len.val - i1.val ≤ k := by omega
    have hle : i1.val ≤ p → i.val ≤ p := fun h => by omega
    have hlt2 : p < i.val → p < i1.val := fun h => by omega
    have hnp : i.val < p → ¬ p < i1.val := fun a b => by omega
    have hnq : p < i.val → ¬ i1.val ≤ p := fun a b => by omega
    have hpp : ¬ i1.val ≤ i.val := by omega
    obtain ⟨c, lab, hc, _hr13⟩ := hrow i.val hil; obtain ⟨hcv, hlab, hlabv⟩ := _hr13
    simp only [hlt, ↓reduceIte, hzr, bind_ok]
    by_cases hcl' : ((zoneRows MI s)[i.val]'hil).class = cls
    · simp only [hcl', ↓reduceIte, hoc, hc, bind_ok]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi1]
        exact ih best bl i1 hk1 (fun h => h1 (hle h)) (fun h => h2 (by
          rcases Nat.lt_or_ge p i.val with h' | h'
          · exact h'
          · exfalso
            rcases Nat.lt_or_eq_of_le h' with h'' | h''
            · exact hnp h'' h
            · subst h''
              exact absurd (hcv.mpr hbp) (by simp)))
      · simp only [↓reduceIte, hlab, bind_ok]
        by_cases hip : i.val = p
        · -- the zone `p` itself: better than any before it
          subst hip
          rcases h1 (Nat.le_refl _) with rfl | ⟨q, rfl, hq⟩
          · simp only [↓reduceIte, bind_ok, hi1]
            exact ih (some i) lab i1 hk1 (fun h => absurd h hpp) (fun _ => ⟨i, rfl, rfl, hlabv⟩)
          · have hgt : decide (lab > bl) = true := by
              simp only [decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv]; rw [hlabv]; exact hq
            simp only [hgt, ↓reduceIte, bind_ok, hi1]
            exact ih (some i) lab i1 hk1 (fun h => absurd h hpp) (fun _ => ⟨i, rfl, rfl, hlabv⟩)
        · have hlt' := hcl i.val hil hip hcl' (hcv.mp rfl)
          have hlab' : lab.val < (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin.length := by
            rw [hlabv]; exact hlt'
          rcases Nat.lt_or_gt_of_ne hip with hip' | hip'
          · -- a zone before `p`: whatever it does, the best has fewer labels than `p`
            rcases best with _ | q
            · simp only [↓reduceIte, bind_ok, hi1]
              exact ih (some i) lab i1 hk1 (fun _ => Or.inr ⟨i, rfl, hlab'⟩)
                (fun h => absurd h (hnp hip'))
            · cases hd : decide (lab > bl)
              · simp only [hd, Bool.false_eq_true, ↓reduceIte, bind_ok, hi1]
                exact ih (some q) bl i1 hk1 (fun h => h1 (hle h)) (fun h => absurd h (hnp hip'))
              · simp only [hd, ↓reduceIte, bind_ok, hi1]
                exact ih (some i) lab i1 hk1 (fun _ => Or.inr ⟨i, rfl, hlab'⟩)
                  (fun h => absurd h (hnp hip'))
          · -- a zone after `p`: fewer labels than `p`, so not better
            obtain ⟨b, rfl, hb, hbl⟩ := h2 hip'
            have hnot : decide (lab > bl) = false := by
              simp only [decide_eq_false_iff_not, gt_iff_lt, UScalar.lt_equiv, not_lt]
              rw [hbl]; exact Nat.le_of_lt hlab'
            simp only [hnot, Bool.false_eq_true, ↓reduceIte, bind_ok, hi1]
            exact ih (some b) bl i1 hk1 (fun h => absurd h (hnq hip')) (fun _ => ⟨b, rfl, hb, hbl⟩)
    · simp only [hcl', ↓reduceIte, bind_ok, hi1]
      exact ih best bl i1 hk1 (fun h => h1 (hle h)) (fun h => h2 (by
          rcases Nat.lt_or_ge p i.val with h' | h'
          · exact h'
          · exfalso
            rcases Nat.lt_or_eq_of_le h' with h'' | h''
            · exact hnp h'' h
            · subst h''
              exact hcl' hcls))

/-! ## Nested zones -/

/-- Every served zone whose origin is strictly below another served zone's of
its class is delegated by it: the outer zone has a cut at or above the inner
origin (RFC 2181 6: "Each zone comprises that subset of the DNS tree that is
at or below the zone's origin, and that is above the cuts that separate the
zone from its children"). `Server::add_zone` refuses an origin its closest
outer zone does not delegate, and an origin with other zones' data below it. -/
def ZonesNested (zones : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) : Prop :=
  ∀ a ∈ zones, ∀ b ∈ zones, a.2.1 = b.2.1 → Dns.Name.AtOrBelow b.1.origin a.1.origin →
    ¬ Dns.Name.Equiv b.1.origin a.1.origin → ∃ c ∈ a.1.cuts, Dns.Name.AtOrBelow b.1.origin c

/-- Of two held zones of a class above a name, one containing it, the other
has fewer labels. -/
theorem closest_of_contains (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s)
    (hnest : ZonesNested (dataOf MI s).zones) (p q : Nat) (hp : p < (zoneRows MI s).length)
    (hq : q < (zoneRows MI s).length) (hcl : ((zoneRows MI s)[q]'hq).class = ((zoneRows MI s)[p]'hp).class)
    (hne : q ≠ p) (n : Dns.Name) (hc : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains n)
    (hb : Dns.Name.AtOrBelow n (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin) :
    (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin.length <
      (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin.length := by
  generalize hP : zoneOf MI s p ((zoneRows MI s)[p]'hp) = P at hc ⊢
  generalize hQ : zoneOf MI s q ((zoneRows MI s)[q]'hq) = Q at hb ⊢
  have hPm : P ∈ (dataOf MI s).zones := hP ▸ DnsResponderStore.zoneOf_mem MI s p hp
  have hQm : Q ∈ (dataOf MI s).zones := hQ ▸ DnsResponderStore.zoneOf_mem MI s q hq
  have hcls : P.2.1 = Q.2.1 := by rw [← hP, ← hQ]; simp only [zoneOf, hcl]
  have hdis : ¬ Dns.Name.Equiv Q.1.origin P.1.origin := by
    have := hg.origins q p hq hp hne hcl
    rw [hP, hQ] at this; exact this
  refine Nat.lt_of_not_le fun hle => ?_
  have hlc : (Dns.Name.canon P.1.origin).length ≤ (Dns.Name.canon Q.1.origin).length := by
    simpa [Dns.Name.canon] using hle
  have hsuf : Dns.Name.AtOrBelow Q.1.origin P.1.origin :=
    List.suffix_of_suffix_length_le hc.1 hb hlc
  have hneq : ¬ Dns.Name.Equiv Q.1.origin P.1.origin := hdis
  obtain ⟨c, hcm, hqc⟩ := hnest P hPm Q hQm hcls hsuf hneq
  exact hc.2 c hcm (DnsResponderStore.below_trans hb hqc)

/-- `best_zone` answers a name a held zone of the class contains from that
zone, when the zones are nested (`ZonesNested`). -/
theorem best_of_contains (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (hnest : ZonesNested (dataOf MI s).zones)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (cls : U16) (p : Nat) (hp : p < (zoneRows MI s).length) (hcls : ((zoneRows MI s)[p]'hp).class = cls)
    (hc : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains n) :
    ∃ b : Usize, responder.store.Server.best_zone MI s x a cls = ok (some b) ∧ b.val = p :=
  best_zone_eq MI hlaw hg x a n rest hv hx cls p hp hcls hc.1 fun q hq hne hqc hb =>
    closest_of_contains MI hg hnest p q hp hq (hqc.trans hcls.symm) hne n hc hb

/-- A held zone that contains a name has no cut above it: `cut_of` finds
none (RFC 1034 4.3.2 step 3b). -/
theorem cut_none_of_contains (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (hz : z.val < s.zones_len.val)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (hzl : z.val < (zoneRows MI s).length)
    (hc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.Contains n) {o : Option Usize}
    (h : responder.store.Server.cut_of MI s z x a = ok o) : o = none := by
  have hgw := hg.toW MI none
  obtain ⟨hzl', hzr⟩ := DnsResponderStore.zone_view MI hlaw hgw z hz
  unfold responder.store.Server.cut_of at h
  rw [hzr, bind_ok] at h
  cases o with
  | none => rfl
  | some b =>
    exfalso
    obtain ⟨⟨hj, y, _hcc⟩, -⟩ := DnsResponderStore.cut_of_loop_spec MI hlaw hgw z x a n
      rest hv hx _ _ _ (origin_at MI hg z.val hzl') (s.records_len.val + 1) none 0#usize 0#usize _
      (by omega) (by simp) (fun _ j hj => by simp at hj) h b rfl
    have hy := _hcc.rr; have hyz := _hcc.zone_eq; have hyk := _hcc.kind_ns
    have hyb := _hcc.below_origin; have hyne := _hcc.ne_origin; have hny := _hcc.above_name
    have hm : y ∈ zoneRRs MI s z.val :=
      (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨b.val, hj, by rw [hyz], hy⟩
    have hns : y.type.val = Dns.RRType.ns := by
      obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
      rw [hty, DnsResponderStore.fin16_val, hyk, DnsResponderStore.NS_val]; rfl
    obtain ⟨-, -, hcov⟩ := DnsResponderStore.cutsOf_props
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl')).1.origin (zoneRRs MI s z.val)
    obtain ⟨c, hcm, hyc⟩ := hcov y hm hns hyb hyne
    exact hc.2 c hcm (DnsResponderStore.below_trans hny hyc)

/-! ## Passes that leave the answer section as it is

The referral and the additional addresses add rows after the answer section
only: `AInv` is `Inv` with the answer section's RRs fixed. -/

/-- `Inv` with the RRs of the answer section `A`. -/
structure AInv (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (ph : responder.resolve.Part) (A : List Dns.RR) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) : Prop where
  good : DnsResponderStore.StoreGood MI config s
  data : (dataOf MI s).held = held
  rows : ∃ L, Built MI s rp L ∧ AllFrom held L ∧ L.Open ph ∧ L.an = A

theorem AInv.mono {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {p q : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AInv MI config held p A s rp) (hpq : rank p ≤ rank q) :
    AInv MI config held q A s rp := by
  have _hs11 := h; have g := _hs11.good; have d := _hs11.data; obtain ⟨L, hb, hf, _hr12⟩ := _hs11.rows
  obtain ⟨ho, ha⟩ := _hr12
  exact {
    good := g,
    data := d,
    rows := ⟨L, hb, hf, ⟨open_mono ho hpq, ha⟩⟩ }

theorem AInv.head {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AInv MI config held ph A s rp) (c : U16) (a b : Bool) :
    AInv MI config held ph A s { rp with rcode := c, aa := a, blocked := b } := by
  have _hs9 := h; have g := _hs9.good; have d := _hs9.data; obtain ⟨L, hb, hf, _hr10⟩ := _hs9.rows
  obtain ⟨ho, ha⟩ := _hr10
  have hb' : Built MI s { rp with rcode := c, aa := a, blocked := b } L := hb.withHead rfl rfl rfl rfl rfl rfl
  exact {
    good := g,
    data := d,
    rows := ⟨L, hb', hf, ⟨ho, ha⟩⟩ }

theorem AInv.toInv {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AInv MI config held ph A s rp) : Inv MI config held ph s rp := by
  have _hs7 := h; have g := _hs7.good; have d := _hs7.data; obtain ⟨L, hb, hf, _hr8⟩ := _hs7.rows
  obtain ⟨ho, -⟩ := _hr8
  exact {
    good := g,
    data := d,
    rows := ⟨L, hb, hf, ho⟩ }

theorem add_an (L : Secs) (part : responder.resolve.Part) (hp : 1 ≤ rank part) (x : Dns.RR) :
    (L.add part x).an = L.an := by
  cases part <;> simp [rank] at hp <;> rfl

/-- `add` after the answer section keeps `AInv`. -/
structure AddAInv (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (part : responder.resolve.Part) (A : List Dns.RR)
    (s s' : responder.Server M Z R B O S X) (rp rp' : responder.write.Reply)
    (r : core.result.Result Usize responder.resolve.Full) : Prop where
  moves : Moves MI rp.staged.val s rp s' rp'
  rcode : rp'.rcode = rp.rcode
  aa : rp'.aa = rp.aa
  blocked : rp'.blocked = rp.blocked
  on_ok : ∀ d, r = .Ok d → AInv MI config held part A s' rp' ∧ True

theorem add_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (part : responder.resolve.Part) (hph : rank ph ≤ rank part) (hpart : 1 ≤ rank part) (i : Usize)
    (owner : responder.resolve.Owner) (m : Dns.Name) (hi : i.val < s.records_len.val)
    (hown : ∀ a l, owner = .Staged a l → m.Valid ∧ l.val = m.flat.length ∧
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat)
    (hk : AddrRow MI s part i)
    {r : core.result.Result Usize responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add MI s rp part i owner = ok (r, s', rp')) :
    AddAInv MI config held part A s s' rp rp' r := by
  have _hs5 := hI; have hg := _hs5.good; have hd := _hs5.data; obtain ⟨L, hb, hf, _hr6⟩ := _hs5.rows
  obtain ⟨ho, ha⟩ := _hr6
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := add_moves MI hlaw s rp part i owner rp.staged.val le_rfl Ls hLs h
  obtain ⟨hg', hd'⟩ := keeps_good MI hmv.keeps hg
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg rp L part i owner m hi hb (open_mono ho hph) hown h
  refine {
    moves := hmv, rcode := e1, aa := e2, blocked := e3, on_ok := fun d hdd => ?_ }
  obtain ⟨hil, y, hy, _hr4⟩ := hadd d hdd; obtain ⟨hb', -, -⟩ := _hr4
  refine ⟨{
    good := hg',
    data := (by rw [hd', hd]),
    rows := ⟨_, hb', allFrom_add hf ?_ (addrRow_type hk hil hy _), ⟨open_add _ (open_mono ho hph), by rw [add_an L part hpart, ha]⟩⟩ }, trivial⟩
  have hyh := held_of_row MI s i.val hil hy
  rw [hd] at hyh
  exact Or.inl ⟨y, hyh, rfl⟩

theorem addresses_of_loop_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} (t : Usize) (six : Bool) (cls : U16)
    (part : responder.resolve.Part) (hpart : 1 ≤ rank part) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → AInv MI config held ph A s rp → rank ph ≤ rank part →
      responder.resolve.Server.addresses_of_loop MI s rp t six cls part i = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → AInv MI config held part A s' rp') := by
  intro n
  induction n with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.addresses_of_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨SameHead.refl rp, fun _ => hI.mono hph⟩
  | succ n ih =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.addresses_of_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, hrow, h⟩ := bind_eq_ok h
      split at h
      · rename_i hcond
        obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨b1, -, h⟩ := bind_eq_ok h
          obtain ⟨b2, -, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            have _hadd := add_ainv MI hlaw hI part hph hpart i .Own [] hi (fun a l h => by cases h)
              (addrRow_of_test MI hlaw hI.good part i hi hrow hcond) h1
            have hm1 := _hadd.moves; have e1 := _hadd.rcode; have e2 := _hadd.aa; have e3 := _hadd.blocked
            have hadd := _hadd.on_ok
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
              obtain ⟨hs, hr⟩ := ih part s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1 le_rfl h
              exact ⟨SameHead.trans ⟨e1, e2, e3⟩ hs, hr⟩
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              obtain ⟨e, rfl⟩ := from_residual_err hr2
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨⟨e1, e2, e3⟩, fun h => by cases h⟩
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            exact ih ph s rp i1 r s' rp' (by omega) hI hph h
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih ph s rp i1 r s' rp' (by omega) hI hph h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih ph s rp i1 r s' rp' (by omega) hI hph h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨SameHead.refl rp, fun _ => hI.mono hph⟩

theorem addresses_of_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (t : Usize) (six : Bool) (cls : U16) (glue : Bool) (hph : rank ph ≤ rank (addrPart glue)) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → AInv MI config held (addrPart glue) A s' rp') := by
  unfold responder.resolve.Server.addresses_of at h
  obtain ⟨part, hpart, h⟩ := bind_eq_ok h
  have hp : part = addrPart glue := by
    unfold addrPart; split at hpart <;> rename_i hg <;> simp only [ok.injEq] at hpart <;> subst hpart <;> simp [hg]
  subst hp
  exact addresses_of_loop_ainv MI hlaw t six cls _ (by unfold addrPart; split <;> simp [rank]) _ ph s rp 0#usize r s' rp' le_rfl hI hph h

theorem addresses_loop_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} (upto : Usize) (pick : responder.resolve.Pick) :
    ∀ m ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (n : Usize) r s' rp',
      upto.val - n.val ≤ m → AInv MI config held ph A s rp → rank ph ≤ rank (pickPart pick) →
      responder.resolve.Server.addresses_loop MI s rp upto pick n = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → AInv MI config held (pickPart pick) A s' rp') := by
  intro m
  induction m with
  | zero =>
    intro ph s rp n r s' rp' hn hI hph h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    simp only [lt_false (by omega : upto.val ≤ n.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨SameHead.refl rp, fun _ => hI.mono hph⟩
  | succ m ih =>
    intro ph s rp n r s' rp' hn hI hph h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    split at h
    · obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨st, -, h⟩ := bind_eq_ok h
      obtain ⟨o, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih ph s rp n1 r s' rp' (by omega) hI hph h
      · obtain ⟨b, -, h⟩ := bind_eq_ok h
        obtain ⟨taken, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨glue, hglue, h⟩ := bind_eq_ok h
          have hgp : addrPart glue = pickPart pick := by
            cases pick <;> simp only [ok.injEq] at hglue <;> subst hglue <;> rfl
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hs1, hI1⟩ := addresses_of_ainv MI hlaw hI _ _ _ glue (by rw [hgp]; exact hph) h1
          obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
            have := add_one_val hn1
            have I1 := hI1 (branch_cont hcf)
            rw [hgp] at I1
            obtain ⟨hs, hr⟩ := ih _ s1 rp1 n1 r s' rp' (by omega) I1 le_rfl h
            exact ⟨hs1.trans hs, hr⟩
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨hs1, fun h => by cases h⟩
        · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
          have := add_one_val hn1
          exact ih ph s rp n1 r s' rp' (by omega) hI hph h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨SameHead.refl rp, fun _ => hI.mono hph⟩

theorem addresses_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (fr upto : Usize) (pick : responder.resolve.Pick) (hph : rank ph ≤ rank (pickPart pick)) {r s' rp'}
    (h : responder.resolve.Server.addresses MI s rp fr upto pick = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → AInv MI config held (pickPart pick) A s' rp') :=
  addresses_loop_ainv MI hlaw upto pick _ ph s rp fr r s' rp' le_rfl hI hph h

theorem additional_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → AInv MI config held .Extra A s' rp') := by
  unfold responder.resolve.Server.additional at h
  exact addresses_ainv MI hlaw hI _ _ .All (by cases ph <;> simp [rank, pickPart]) h

/-- The end of `referral`: the glue, then the other addresses. -/
theorem referral_tail_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (hph : rank ph ≤ rank .Glue) (fr upto : Usize) {r1 s1 rp1}
    (h1 : responder.resolve.Server.addresses MI s rp fr upto .Glue = ok (r1, s1, rp1)) {res}
    (h : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        responder.resolve.Server.addresses MI s1 rp1 fr upto responder.resolve.Pick.NotGlue
      | core.ops.control_flow.ControlFlow.Break residual =>
        do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame responder.resolve.Full) residual
        ok (r2, s1, rp1)) = ok res) :
    SameHead rp res.2.2 ∧ (res.1 = .Ok () → AInv MI config held .Extra A res.2.1 res.2.2) := by
  obtain ⟨hs1, hI1⟩ := addresses_ainv MI hlaw hI fr upto .Glue hph h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨hs2, hI2⟩ := addresses_ainv MI hlaw (hI1 (branch_cont hcf)) fr upto .NotGlue (by simp [rank, pickPart]) h
    exact ⟨hs1.trans hs2, hI2⟩
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq] at h; subst h
    exact ⟨hs1, fun h => by cases h⟩

theorem referral_loop_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} (z owner : Usize) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → AInv MI config held ph A s rp → rank ph ≤ rank .Authority →
      responder.resolve.Server.referral_loop MI s rp z owner i = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → AInv MI config held .Extra A s' rp') := by
  intro n
  induction n with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.referral_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    obtain ⟨upto, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact referral_tail_ainv MI hlaw hI (by cases ph <;> simp_all [rank]) _ _ h1 h
  | succ n ih =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.referral_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          have _hadd := add_ainv MI hlaw hI .Authority hph (by simp [rank]) i .Own [] hi
            (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
          have hm1 := _hadd.moves; have e1 := _hadd.rcode; have e2 := _hadd.aa; have e3 := _hadd.blocked
          have hadd := _hadd.on_ok
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
            obtain ⟨hs, hr⟩ := ih .Authority s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1 le_rfl h
            exact ⟨SameHead.trans ⟨e1, e2, e3⟩ hs, hr⟩
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨⟨e1, e2, e3⟩, fun h => by cases h⟩
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih ph s rp i1 r s' rp' (by omega) hI hph h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih ph s rp i1 r s' rp' (by omega) hI hph h
    · obtain ⟨upto, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact referral_tail_ainv MI hlaw hI (by cases ph <;> simp_all [rank]) _ _ h1 h

theorem referral_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (hph : rank ph ≤ rank .Authority) (z cut : Usize) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    rp'.rcode = responder.write.NOERROR ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
      (r = .Ok () → AInv MI config held .Extra A s' rp') := by
  unfold responder.resolve.Server.referral at h
  obtain ⟨rr, -, h⟩ := bind_eq_ok h
  have hI' := hI.head responder.write.NOERROR rp.aa rp.blocked
  obtain ⟨⟨e1, e2, e3⟩, hr⟩ := referral_loop_ainv MI hlaw z rr.owner _ ph s _ 0#usize r s' rp' le_rfl hI' hph h
  exact ⟨e1, e2, e3, hr⟩

/-- `negative` (`AInv`): the zone's SOA, with the negative answer's TTL, at the end
of the authority section, and `rcode`; or `Full`. -/
theorem negative_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (hph : rank ph ≤ rank .Authority) (z : Usize) (hz : z.val < s.zones_len.val) (rcode : U16)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp')) :
    Moves MI rp.staged.val s rp s' rp' ∧
    (r = .Ok () → AInv MI config held .Authority A s' rp' ∧ rp'.rcode = rcode ∧ rp'.aa = rp.aa ∧
      rp'.blocked = rp.blocked) := by
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := negative_moves MI hlaw s rp z rcode rp.staged.val le_rfl Ls hLs h
  refine ⟨hmv, fun hr => ?_⟩
  have _hs2 := hI; have hg := _hs2.good; have hd := _hs2.data; obtain ⟨L, hb, hf, _hr3⟩ := _hs2.rows
  obtain ⟨ho, ha⟩ := _hr3
  have ho' : L.Open .Authority := open_mono ho hph
  obtain ⟨hg0, he0⟩ := ho'
  obtain ⟨hzl, hzr⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) z hz
  obtain ⟨rs, _hs⟩ := (hg.zoneRowsOk z.val hzl).soa
  have hrs := _hs.row_eq; have hrz := _hs.zone_eq; have hrk := _hs.kind_soa
  have hsoa : ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val < s.records_len.val := by
    have := (List.getElem?_eq_some_iff.mp hrs).1
    rw [DnsResponderStore.recordRows_length MI (hg.toW MI none)] at this; exact this
  unfold responder.resolve.Server.negative at h
  obtain ⟨zr, hzr', h⟩ := bind_eq_ok h
  rw [hzr, ok.injEq] at hzr'; subst hzr'
  obtain ⟨row, hrow, h⟩ := bind_eq_ok h
  obtain ⟨oc, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨mn, -, h⟩ := bind_eq_ok h
  obtain ⟨cl, -, h⟩ := bind_eq_ok h
  obtain ⟨ttl, httl, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have hb' : Built MI s { rp with rcode := rcode } L := hb.withHead rfl rfl rfl rfl rfl rfl
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg { rp with rcode := rcode } L .Authority _ .Own [] hsoa hb'
    ⟨hg0, he0⟩ (fun a l h => by cases h) h1
  obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s
  obtain ⟨hm1, -⟩ := add_moves MI hlaw s { rp with rcode := rcode } .Authority _ .Own 0 (Nat.zero_le _) Ls1 hLs1 h1
  obtain ⟨hg1, hd1⟩ := keeps_good MI hm1.keeps hg
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · have hr1 := branch_cont hcf
    obtain ⟨hil, y, hy, _hr1⟩ := hadd _ hr1; obtain ⟨hb1, -, -⟩ := _hr1
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, s2⟩, hp, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hi2v := DnsResponderStore.add_val hi2
    have hnv := DnsResponderStore.sub_val hn
    have h1v : (1#usize : Usize).val = 1 := rfl
    have hbN : Built MI s1 rp1 { L with ns := L.ns ++ [{ y with «name» := y.name }] } := by
      have := hb1; simp only [Secs.add] at this; exact this
    have hb2 := built_ttl MI hlaw hbN hg0 he0 n (by omega) ttl hr2 hp
    have hk2 := put_keeps MI hlaw s1 n _ 0 hp
    obtain ⟨hg2, hd2⟩ := keeps_good MI (hm1.keeps.trans hk2) hg
    have hyh := held_of_row MI s _ hil hy
    have hty : y.type.val = Dns.RRType.soa := by
      obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
      have : (recordRows MI s)[((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val]'hil = rs :=
        Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hrs)
      rw [hty, DnsResponderStore.fin16_val, this]; exact hrk
    refine ⟨{
      good := hg2,
      data := (by rw [hd2, hd]),
      rows := ⟨_, hb2, allFrom_ns ?_ ?_, ⟨⟨hg0, he0⟩, ha⟩⟩ }, e1, e2, e3⟩
    · exact ⟨fun x hx => hf.1 x (by simpa [Secs.all] using hx), fun x hx => hf.2 x (by simpa using hx)⟩
    · rw [hd] at hyh
      exact Or.inr (Or.inl ⟨y, hyh, hty, ⟨soa_ttl_le MI hlaw hg hsoa hil hy hrow httl, rfl⟩⟩)
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    cases hr



end DnsResponderLookupNegative
