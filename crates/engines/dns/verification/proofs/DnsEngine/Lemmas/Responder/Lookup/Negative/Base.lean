import DnsEngine.Effect.Responder.Resolve.Addresses
import DnsEngine.Lemmas.Responder.Store.SpecFields
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Effect.Responder.Resolve.AddressesOf
import DnsEngine.Effect.Responder.Resolve.Referral
import DnsEngine.Effect.Responder.Resolve.Negative
import DnsEngine.Effect.Responder.Store.NameExists
import DnsEngine.Effect.Responder.Store.BestZone
import DnsEngine.Effect.Responder.Store.CutOf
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
open DnsEffect.Responder.Store (Fold BestZone NameExists NameExists.Hit NameExists.Pass)

namespace DnsResponderLookupNegative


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
  obtain ⟨r, hr⟩ := DnsResponderSpec.nameExists_iff.mp hx
  exact DnsResponderSpec.nameExists_iff.mpr ⟨r,
    { mem := hr.mem, rclass := hr.rclass, in_zone := hr.in_zone,
      below := DnsResponderStore.below_congr (DnsResponderStore.eqv_refl _) h hr.below }⟩

theorem contains_congr {z : Dns.Zone} {n n' : Dns.Name} (h : Dns.Name.Equiv n n') (hx : z.Contains n) :
    z.Contains n' := by
  obtain ⟨ho, hc⟩ := hx
  refine ⟨DnsResponderStore.below_congr h (DnsResponderStore.eqv_refl _) ho, fun c hcm hb => ?_⟩
  exact hc c hcm (DnsResponderStore.below_congr (DnsResponderStore.eqv_symm h)
    (DnsResponderStore.eqv_refl _) hb)

theorem dnameMatch_congr {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {n n' : Dns.Name}
    (h : Dns.Name.Equiv n n') (hx : z.DnameMatch cls cfg n) : z.DnameMatch cls cfg n' := by
  obtain ⟨d, hd⟩ := DnsResponderSpec.dnameMatch_iff.mp hx
  exact DnsResponderSpec.dnameMatch_iff.mpr ⟨d,
    { mem := hd.mem, rclass := hd.rclass, type := hd.type, in_zone := hd.in_zone,
      below := DnsResponderStore.below_congr h (DnsResponderStore.eqv_refl _) hd.below,
      ne := fun he => hd.ne (DnsResponderStore.eqv_trans h he) }⟩

theorem equiv_length {n n' : Dns.Name} (h : Dns.Name.Equiv n n') : n.length = n'.length := by
  have := congrArg List.length h
  simpa [Dns.Name.canon] using this

/-- A wildcard source of a name is one of every name DNS compares equal to
it, with the same labels after the `*`, compared as DNS compares them. -/
theorem wildcardSource_congr {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {n n' src : Dns.Name}
    (h : Dns.Name.Equiv n n') (hw : Dns.WildcardSource z cls cfg n src) :
    ∃ src', Dns.WildcardSource z cls cfg n' src' ∧ Dns.Name.Equiv src src' := by
  have hw' := DnsResponderSpec.wildcardSource_iff.mp hw
  obtain ⟨k, f⟩ := hw'.closest
  have hd := eqv_drop h k
  have hs : Dns.Name.Equiv src (Dns.wildcardLabel :: n'.drop k) := by
    rw [f.src_eq]; exact eqv_cons hd _
  have hW : Dns.WildcardSource z cls cfg n' (Dns.wildcardLabel :: n'.drop k) :=
    DnsResponderSpec.wildcardSource_iff.mpr
      { contains := contains_congr h hw'.contains,
        absent := fun hx => hw'.absent (nameExists_congr (DnsResponderStore.eqv_symm h) hx),
        closest := ⟨k,
          { pos := f.pos,
            le := (by rw [← equiv_length h]; exact f.le),
            encloser := nameExists_congr hd f.encloser,
            closest := fun j hj hjk hx =>
              f.closest j hj hjk (nameExists_congr (DnsResponderStore.eqv_symm (eqv_drop h j)) hx),
            src_eq := rfl,
            src_exists := nameExists_congr hs f.src_exists }⟩ }
  exact ⟨Dns.wildcardLabel :: n'.drop k, hW, hs⟩

/-- RFC 4592 2.2.1: a name has one closest encloser, so one wildcard source. -/
theorem wildcardSource_unique {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {n s1 s2 : Dns.Name}
    (h1 : Dns.WildcardSource z cls cfg n s1) (h2 : Dns.WildcardSource z cls cfg n s2) : s1 = s2 := by
  obtain ⟨k1, f1⟩ := (DnsResponderSpec.wildcardSource_iff.mp h1).closest
  obtain ⟨k2, f2⟩ := (DnsResponderSpec.wildcardSource_iff.mp h2).closest
  rw [f1.src_eq, f2.src_eq]
  rcases Nat.lt_trichotomy k1 k2 with hlt | heq | hgt
  · exact absurd f1.encloser (f2.closest k1 f1.pos hlt)
  · rw [heq]
  · exact absurd f2.encloser (f1.closest k2 f2.pos hgt)

theorem sameRR_rename {x a : Dns.RR} {n n' : Dns.Name} (h : Dns.SameRR x { a with «name» := n })
    (he : Dns.Name.Equiv n n') : Dns.SameRR x { a with «name» := n' } := by
  have hs := DnsResponderStore.sameRRSet_iff.mp h.1
  exact ⟨DnsResponderStore.sameRRSet_iff.mpr
    { owner := DnsResponderStore.eqv_trans hs.owner he, rclass := hs.rclass, type := hs.type,
      covered := hs.covered, nxt := hs.nxt }, h.2⟩

/-- The second conjunct of `Dns.ZoneWildcardRules` for the name `n` reached
from the question `qn`: when `n` does not exist in zone `z` and no DNAME of
`z` is above it, the wildcard that covers it answers (RFC 1034 4.3.2 step
3c, 4.3.3, RFC 4592 3.3.1) and NXDOMAIN is not given, the wildcard's CNAME
is synthesized even with NXDOMAIN, and with no wildcard the answer is an
authoritative NXDOMAIN (RFC 2308 2.1, RFC 6604 3). -/
def AbsentRules (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR) (qn : Dns.Question)
    (full : Dns.Message) (n : Dns.Name) (minimalAny : Bool := false) : Prop :=
  ¬ z.NameExists cls configured n → ¬ z.DnameMatch cls configured n →
    ((∃ src, Dns.WildcardSource z cls configured n src ∧
        (qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
          (¬ ∃ c ∈ configured, c.rclass = cls ∧ Dns.Name.Equiv c.name src ∧
            c.type.val = Dns.RRType.cname) ∨
          Dns.BesideCnameAnswers cls configured qn.qtype.val src)) →
      full.rcode ≠ Dns.Rcode.nxDomain ∧ full.rcode ≠ Dns.Rcode.yxDomain) ∧
    (∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.noError →
      if minimalAny && qn.qtype.val == Dns.RRType.any then
        (∃ a ∈ configured, a.rclass = cls ∧ Dns.Name.Equiv a.name src ∧
          (Dns.QuestionSelectsType qn.qtype.val a.type.val ∨ a.type.val = Dns.RRType.cname) ∧
          (a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers cls configured qn.qtype.val src)) →
        ∃ t, (∃ a ∈ configured, a.rclass = cls ∧ Dns.Name.Equiv a.name src ∧ a.type.val = t) ∧
          ∀ a ∈ configured, a.rclass = cls → Dns.Name.Equiv a.name src → a.type.val = t →
            ∃ x ∈ full.answer, Dns.SameRR x { a with «name» := n }
      else
        ∀ a ∈ configured, a.rclass = cls → Dns.Name.Equiv a.name src →
          (Dns.QuestionSelectsType qn.qtype.val a.type.val ∨ a.type.val = Dns.RRType.cname) →
          (a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers cls configured qn.qtype.val src) →
          ∃ x ∈ full.answer, Dns.SameRR x { a with «name» := n }) ∧
    (∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.noError →
      Dns.BesideCnameAnswers cls configured qn.qtype.val src →
      ∀ x ∈ full.answer, x.rclass = cls → Dns.Name.Equiv x.name n → x.type.val ≠ Dns.RRType.cname) ∧
    (∀ src, Dns.WildcardSource z cls configured n src →
      full.rcode = Dns.Rcode.nxDomain ∨ full.rcode = Dns.Rcode.yxDomain →
      qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
      ∀ c ∈ configured, c.rclass = cls → Dns.Name.Equiv c.name src →
        c.type.val = Dns.RRType.cname →
        ∃ x ∈ full.answer, Dns.SameRR x { c with «name» := n }) ∧
    ((¬ ∃ src, Dns.WildcardSource z cls configured n src) →
      full.rcode = Dns.Rcode.nxDomain ∧ full.header.aa = true)

/-- The conclusion of `AbsentRules`, by name. -/
@[mk_iff absentParts_iff]
structure AbsentParts (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR) (qn : Dns.Question)
    (full : Dns.Message) (n : Dns.Name) (minimalAny : Bool := false) : Prop where
  notNx : (∃ src, Dns.WildcardSource z cls configured n src ∧
      (qn.qtype.val = Dns.RRType.cname ∨ qn.qtype.val = Dns.RRType.any ∨
        (¬ ∃ c ∈ configured, c.rclass = cls ∧ Dns.Name.Equiv c.name src ∧
          c.type.val = Dns.RRType.cname) ∨
        Dns.BesideCnameAnswers cls configured qn.qtype.val src)) →
    full.rcode ≠ Dns.Rcode.nxDomain ∧ full.rcode ≠ Dns.Rcode.yxDomain
  answers : ∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.noError →
    if minimalAny && qn.qtype.val == Dns.RRType.any then
      (∃ a ∈ configured, a.rclass = cls ∧ Dns.Name.Equiv a.name src ∧
        (Dns.QuestionSelectsType qn.qtype.val a.type.val ∨ a.type.val = Dns.RRType.cname) ∧
        (a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers cls configured qn.qtype.val src)) →
      ∃ t, (∃ a ∈ configured, a.rclass = cls ∧ Dns.Name.Equiv a.name src ∧ a.type.val = t) ∧
        ∀ a ∈ configured, a.rclass = cls → Dns.Name.Equiv a.name src → a.type.val = t →
          ∃ x ∈ full.answer, Dns.SameRR x { a with «name» := n }
    else
      ∀ a ∈ configured, a.rclass = cls → Dns.Name.Equiv a.name src →
        (Dns.QuestionSelectsType qn.qtype.val a.type.val ∨ a.type.val = Dns.RRType.cname) →
        (a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers cls configured qn.qtype.val src) →
        ∃ x ∈ full.answer, Dns.SameRR x { a with «name» := n }
  noCname : ∀ src, Dns.WildcardSource z cls configured n src → full.rcode = Dns.Rcode.noError →
    Dns.BesideCnameAnswers cls configured qn.qtype.val src →
    ∀ x ∈ full.answer, x.rclass = cls → Dns.Name.Equiv x.name n → x.type.val ≠ Dns.RRType.cname
  synth : ∀ src, Dns.WildcardSource z cls configured n src →
    full.rcode = Dns.Rcode.nxDomain ∨ full.rcode = Dns.Rcode.yxDomain →
    qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
    ∀ c ∈ configured, c.rclass = cls → Dns.Name.Equiv c.name src →
      c.type.val = Dns.RRType.cname →
      ∃ x ∈ full.answer, Dns.SameRR x { c with «name» := n }
  nx : (¬ ∃ src, Dns.WildcardSource z cls configured n src) →
    full.rcode = Dns.Rcode.nxDomain ∧ full.header.aa = true

theorem absentRules_iff {z : Dns.Zone} {cls : Fin (2 ^ 16)} {configured : List Dns.RR} {qn : Dns.Question}
    {full : Dns.Message} {n : Dns.Name} {minimalAny : Bool} :
    AbsentRules z cls configured qn full n minimalAny ↔
      (¬ z.NameExists cls configured n → ¬ z.DnameMatch cls configured n →
        AbsentParts z cls configured qn full n minimalAny) := by
  simp only [AbsentRules, absentParts_iff]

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
  have hb' := DnsResponderSpec.besideCnameAnswers_iff.mp hb
  obtain ⟨r, hr⟩ := hb'.row
  exact DnsResponderSpec.besideCnameAnswers_iff.mpr
    { kind := hb'.kind,
      row := ⟨r,
        { mem := hr.mem, rclass := hr.rclass, owner := DnsResponderStore.eqv_trans hr.owner h,
          type := hr.type }⟩ }

/-- `AbsentRules` carries over to every name DNS compares equal. -/
theorem absentRules_congr {z : Dns.Zone} {cls : Fin (2 ^ 16)} {cfg : List Dns.RR} {qn : Dns.Question}
    {full : Dns.Message} {n n' : Dns.Name} {minimalAny : Bool} (he : Dns.Name.Equiv n n')
    (h : AbsentRules z cls cfg qn full n minimalAny) :
    AbsentRules z cls cfg qn full n' minimalAny := by
  have he' := DnsResponderStore.eqv_symm he
  rw [absentRules_iff] at h ⊢
  intro hx hd
  have H := h (fun h => hx (nameExists_congr he h)) (fun h => hd (dnameMatch_congr he h))
  have h1 := H.notNx; have h2 := H.answers; have hb3 := H.noCname; have h3 := H.synth; have h4 := H.nx
  refine { notNx := ?_, answers := ?_, noCname := ?_, synth := ?_, nx := ?_ }
  · rintro ⟨src', hw', hc⟩
    obtain ⟨src, hw, hs⟩ := wildcardSource_congr he' hw'
    refine h1 ⟨src, hw, ?_⟩
    rcases hc with hc | hc | hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · refine Or.inr (Or.inr (Or.inl fun hc' => hc ?_))
      obtain ⟨c, hc'⟩ := DnsResponderSpec.cnameRow_exists_iff.mp hc'
      exact DnsResponderSpec.cnameRow_exists_iff.mpr ⟨c,
        { mem := hc'.mem, rclass := hc'.rclass,
          owner := DnsResponderStore.eqv_trans hc'.owner (DnsResponderStore.eqv_symm hs), type := hc'.type }⟩
    · exact Or.inr (Or.inr (Or.inr (beside_congr hs hc)))
  · intro src' hw' hr
    obtain ⟨src, hw, hs⟩ := wildcardSource_congr he' hw'
    have h2' := h2 src hw hr
    split
    · rename_i hm
      simp only [hm, ↓reduceIte] at h2'
      rintro ⟨a, ha, hac, han, hat, hnb⟩
      obtain ⟨t, ⟨a0, ha0, ha0c, ha0n, ha0t⟩, hall⟩ := h2' ⟨a, ha, hac, DnsResponderStore.eqv_trans han hs, hat,
        fun h5 hB => hnb h5 (beside_congr (DnsResponderStore.eqv_symm hs) hB)⟩
      refine ⟨t, ⟨a0, ha0, ha0c, DnsResponderStore.eqv_trans ha0n (DnsResponderStore.eqv_symm hs), ha0t⟩,
        fun a1 ha1 ha1c ha1n ha1t => ?_⟩
      obtain ⟨x, hx, hsx⟩ := hall a1 ha1 ha1c (DnsResponderStore.eqv_trans ha1n hs) ha1t
      exact ⟨x, hx, sameRR_rename hsx he⟩
    · rename_i hm
      simp only [hm] at h2'
      intro a ha hac han hat hnb
      obtain ⟨x, hx, hsx⟩ := h2' a ha hac (DnsResponderStore.eqv_trans han hs) hat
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
    {minimalAny : Bool} (vs : List Dns.Name)
    (hclose : ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n →
      ∃ v ∈ vs, Dns.Name.Equiv v n)
    (hv : ∀ qn ∈ q.question, qn.qclass = cls → ∀ v ∈ vs, z.Contains v → AbsentRules z cls cfg qn full v minimalAny) :
    ∀ qn ∈ q.question, qn.qclass = cls → ∀ n, Dns.AnswerName qn full.answer cls n → z.Contains n →
      AbsentRules z cls cfg qn full n minimalAny := by
  intro qn hq hc n hn hz
  obtain ⟨v, hvm, he⟩ := hclose qn hq hc n hn
  exact absentRules_congr he (hv qn hq hc v hvm (contains_congr (DnsResponderStore.eqv_symm he) hz))

/-! ## `name_exists` -/

/-- Record row `j` of zone `z` stands for `y`, owned by the name `n` or a
name below it. -/
structure RowUnder (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (n : Dns.Name) (j : Nat) (y : Dns.RR) : Prop where
  lt : j < (recordRows MI s).length
  rr : rrOf (octetsOf MI s) ((recordRows MI s)[j]'lt) = some y
  zone : ((recordRows MI s)[j]'lt).zone = z
  below : Dns.Name.AtOrBelow y.name n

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
  let P : Nat → Prop := fun j => ∃ y, RowUnder MI s z n j y
  have hstep : ∀ i : Usize, i.val < s.records_len.val →
      DnsEffect.Responder.Store.Scan.Step P (NameExists.Pass MI s z x a)
        (fun i v => v = true ∧ NameExists.Hit MI s z x a i) false i := by
    intro i hi
    obtain ⟨hil, y, hrec, hy⟩ := DnsResponderStore.row_view MI hlaw hg i hi
    obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
    by_cases hz : ((recordRows MI s)[i.val]'hil).zone = z
    · obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_below_rfc oc x _ a y.name n _ _ hy.owner.1 hv
        (DnsResponderStore.drop_of_nameAt oc hov hy.owner) hx
      cases c
      · refine .next ?_ (.miss hrec hz hoc hc)
        rintro ⟨y', f⟩
        have hy' := f.rr
        rw [hy.rr, Option.some.injEq] at hy'; subst hy'
        exact absurd (hcv.mpr f.below) (by simp)
      · have hp : P i.val := ⟨y, { lt := hil, rr := hy.rr, zone := hz, below := hcv.mp rfl }⟩
        exact .found hp true ⟨rfl, .mk hrec hz hoc hc⟩ (by simp)
    · refine .next ?_ (.other hrec hz)
      rintro ⟨y', f⟩
      exact hz f.zone
  obtain ⟨b, hb, hiff⟩ := DnsEffect.Responder.Store.Scan.build P (by scalar_tac) hstep
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨b, (DnsEffect.Responder.Store.name_exists_effect MI s z x a b).mpr hb, ?_⟩
  rw [hiff]
  constructor
  · intro hall j hj y hy hz he
    exact hall j (by simp) (DnsResponderStore.lt_records MI hg hj)
      ⟨y, { lt := hj, rr := hy, zone := hz, below := he }⟩
  · rintro hall j - hj ⟨y, f⟩
    exact hall j f.lt y f.rr f.zone f.below

/-- The rules every RR of a held zone meets: its class and its owner at or
below the origin. -/
theorem zone_rr_facts (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (p : Nat)
    (hp : p < (zoneRows MI s).length) :
    ∀ r ∈ (zoneOf MI s p (zoneRows MI s)[p]).2.2, r.rclass = (zoneOf MI s p (zoneRows MI s)[p]).2.1 ∧
      Dns.Name.AtOrBelow r.name (zoneOf MI s p (zoneRows MI s)[p]).1.origin :=
  (hg.zones _ (DnsResponderStore.zoneOf_mem MI s p hp)).in_zone

/-- Record row `j` of `rows` (over the octets `o`) holds the RR `y` of held
zone `p`, owned by `n` or a name below it. -/
structure RowBelow (rows : List responder.RecordRow) (o : Dns.Bytes) (p : Nat)
    (n : Dns.Name) (j : Nat) (hj : j < rows.length) (y : Dns.RR) : Prop where
  rr : rrOf o (rows[j]'hj) = some y
  zone : (rows[j]'hj).zone.val = p
  below : Dns.Name.AtOrBelow y.name n

/-- RFC 1034 4.3.3, RFC 4592 2.2.2: the name exists in held zone `p` exactly
when a record row of `p` is owned by it or by a name below it. -/
theorem nameExists_iff (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (p : Nat)
    (hp : p < (zoneRows MI s).length) (n : Dns.Name) :
    (zoneOf MI s p (zoneRows MI s)[p]).1.NameExists (zoneOf MI s p (zoneRows MI s)[p]).2.1
        (zoneOf MI s p (zoneRows MI s)[p]).2.2 n ↔
      ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y, RowBelow (recordRows MI s) (octetsOf MI s) p n j hj y := by
  have hf := zone_rr_facts MI hg p hp
  rw [DnsResponderSpec.nameExists_iff]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨j, hj, hz, hy⟩ := (DnsResponderStore.mem_zoneRRs MI s p r).mp hr.mem
    exact ⟨j, hj, r, { rr := hy, zone := hz, below := hr.below }⟩
  · rintro ⟨j, hj, y, hrow⟩
    have hm : y ∈ (zoneOf MI s p (zoneRows MI s)[p]).2.2 :=
      (DnsResponderStore.mem_zoneRRs MI s p y).mpr ⟨j, hj, hrow.zone, hrow.rr⟩
    exact ⟨y, { mem := hm, rclass := (hf y hm).1, in_zone := (hf y hm).2, below := hrow.below }⟩

/-! ## `best_zone` -/

theorem usize_succ (i : Usize) (h : i.val + 1 ≤ Usize.max) : ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
  obtain ⟨i1, hi1, -⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨i1, hi1, DnsResponderLookupFrame.add_one_val hi1⟩

/-- The origin of held zone `q`, as the spec reads it, is a name in line in
the octets. -/
theorem origin_at (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : DnsResponderStore.StoreGoodW MI w config s) (q : Nat)
    (hq : q < (zoneRows MI s).length) :
    DnsResponderStore.NameAt (octetsOf MI s) s.octets_len.val ((zoneRows MI s)[q]'hq).origin.val
      ((zoneRows MI s)[q]'hq).origin_len.val (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin := by
  obtain ⟨m, hm⟩ := (hg.zoneRowsOk q hq).origin
  have e : (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin = m := by
    simp only [zoneOf, DnsResponderStore.nameAt_of hm, Option.getD_some]
  rw [e]; exact hm

/-- What `best_zone` reads of a zone row's origin: whether the name at `a`
in `x` is at or below it (`c`), and its label count (`lab`). -/
structure OriginRead (x : Slice U8) (a : Usize) (oc : Slice U8) (origin : Usize) (n zo : Dns.Name)
    (c : Bool) (lab : Usize) : Prop where
  below : zones.below x a oc origin = ok c
  below_iff : c = true ↔ Dns.Name.AtOrBelow n zo
  labels : zones.labels oc origin = ok lab
  labels_val : lab.val = zo.length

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
      OriginRead x a oc ((zoneRows MI s)[q]'hq).origin n (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin
        c lab := by
    intro q hq
    have hm := origin_at MI (hg.toW MI none) q hq
    have hd := DnsResponderStore.drop_of_nameAt oc hov hm
    obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n _ rest _ hv hm.1 hx hd
    obtain ⟨lab, hlab, hlabv⟩ := DnsEngineNames.zones_labels_rfc oc _ _ _ hm.1 hd
    exact ⟨c, lab, { below := hc, below_iff := hcv, labels := hlab, labels_val := hlabv }⟩
  suffices H : ∀ k (best : Option Usize) (bl i : Usize), s.zones_len.val - i.val ≤ k →
      (i.val ≤ p → best = none ∨ ∃ q, best = some q ∧
        bl.val < (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin.length) →
      (p < i.val → ∃ b, best = some b ∧ b.val = p ∧
        bl.val = (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin.length) →
      ∃ b : Usize, BestZone MI s x a cls i ⟨best, bl⟩ (some b) ∧ b.val = p by
    obtain ⟨b, hf, hb⟩ := H _ none 0#usize 0#usize le_rfl (fun _ => Or.inl rfl) (fun h => absurd h (by simp))
    exact ⟨b, (DnsEffect.Responder.Store.best_zone_effect MI s x a cls _).mpr hf, hb⟩
  intro k
  induction k with
  | zero =>
    intro best bl i hk h1 h2
    obtain ⟨b, rfl, hb, -⟩ := h2 (by omega)
    exact ⟨b, Fold.done (by omega), hb⟩
  | succ k ih =>
    intro best bl i hk h1 h2
    by_cases hlt : i.val < s.zones_len.val
    swap
    · obtain ⟨b, rfl, hb, -⟩ := h2 (by omega)
      exact ⟨b, Fold.done (by omega), hb⟩
    have hi : i.val < s.zones_len.val := hlt
    obtain ⟨hil, hzr⟩ := DnsResponderStore.zone_view MI hlaw hgw i hi
    obtain ⟨i1, -, hi1v⟩ := usize_succ i (by scalar_tac)
    have hk1 : s.zones_len.val - i1.val ≤ k := by omega
    have hle : i1.val ≤ p → i.val ≤ p := fun h => by omega
    have hnp : i.val < p → ¬ p < i1.val := fun a b => by omega
    have hnq : p < i.val → ¬ i1.val ≤ p := fun a b => by omega
    have hpp : ¬ i1.val ≤ i.val := by omega
    obtain ⟨c, lab, fo⟩ := hrow i.val hil
    by_cases hcl' : ((zoneRows MI s)[i.val]'hil).class = cls
    · cases c
      · obtain ⟨b, hf, hb⟩ := ih best bl i1 hk1 (fun h => h1 (hle h)) (fun h => h2 (by
          rcases Nat.lt_or_ge p i.val with h' | h'
          · exact h'
          · exfalso
            rcases Nat.lt_or_eq_of_le h' with h'' | h''
            · exact hnp h'' h
            · subst h''
              exact absurd (fo.below_iff.mpr hbp) (by simp)))
        exact ⟨b, Fold.next hi (.notBelow hzr hcl' hoc fo.below) hi1v hf, hb⟩
      · by_cases hip : i.val = p
        · -- the zone `p` itself: better than any before it
          subst hip
          rcases h1 (Nat.le_refl _) with rfl | ⟨q, rfl, hq⟩
          · obtain ⟨b, hf, hb⟩ := ih (some i) lab i1 hk1 (fun h => absurd h hpp)
              (fun _ => ⟨i, rfl, rfl, fo.labels_val⟩)
            exact ⟨b, Fold.next hi (.better hzr hcl' hoc fo.below fo.labels rfl) hi1v hf, hb⟩
          · have hgt : decide (lab > bl) = true := by
              simp only [decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv]; rw [fo.labels_val]; exact hq
            obtain ⟨b, hf, hb⟩ := ih (some i) lab i1 hk1 (fun h => absurd h hpp)
              (fun _ => ⟨i, rfl, rfl, fo.labels_val⟩)
            exact ⟨b, Fold.next hi (.better hzr hcl' hoc fo.below fo.labels hgt) hi1v hf, hb⟩
        · have hlt' := hcl i.val hil hip hcl' (fo.below_iff.mp rfl)
          have hlab' : lab.val < (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin.length := by
            rw [fo.labels_val]; exact hlt'
          rcases Nat.lt_or_gt_of_ne hip with hip' | hip'
          · -- a zone before `p`: whatever it does, the best has fewer labels than `p`
            rcases best with _ | q
            · obtain ⟨b, hf, hb⟩ := ih (some i) lab i1 hk1 (fun _ => Or.inr ⟨i, rfl, hlab'⟩)
                (fun h => absurd h (hnp hip'))
              exact ⟨b, Fold.next hi (.better hzr hcl' hoc fo.below fo.labels rfl) hi1v hf, hb⟩
            · cases hd : decide (lab > bl)
              · obtain ⟨b, hf, hb⟩ := ih (some q) bl i1 hk1 (fun h => h1 (hle h))
                  (fun h => absurd h (hnp hip'))
                exact ⟨b, Fold.next hi (.worse hzr hcl' hoc fo.below fo.labels hd) hi1v hf, hb⟩
              · obtain ⟨b, hf, hb⟩ := ih (some i) lab i1 hk1 (fun _ => Or.inr ⟨i, rfl, hlab'⟩)
                  (fun h => absurd h (hnp hip'))
                exact ⟨b, Fold.next hi (.better hzr hcl' hoc fo.below fo.labels hd) hi1v hf, hb⟩
          · -- a zone after `p`: fewer labels than `p`, so not better
            obtain ⟨b, rfl, hb, hbl⟩ := h2 hip'
            have hnot : decide (lab > bl) = false := by
              simp only [decide_eq_false_iff_not, gt_iff_lt, UScalar.lt_equiv, not_lt]
              rw [hbl]; exact Nat.le_of_lt hlab'
            obtain ⟨b', hf, hb'⟩ := ih (some b) bl i1 hk1 (fun h => absurd h (hnq hip'))
              (fun _ => ⟨b, rfl, hb, hbl⟩)
            exact ⟨b', Fold.next hi (.worse hzr hcl' hoc fo.below fo.labels hnot) hi1v hf, hb'⟩
    · obtain ⟨b, hf, hb⟩ := ih best bl i1 hk1 (fun h => h1 (hle h)) (fun h => h2 (by
          rcases Nat.lt_or_ge p i.val with h' | h'
          · exact h'
          · exfalso
            rcases Nat.lt_or_eq_of_le h' with h'' | h''
            · exact hnp h'' h
            · subst h''
              exact hcl' hcls))
      exact ⟨b, Fold.next hi (.otherClass hzr hcl') hi1v hf, hb⟩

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
  obtain ⟨zr, hzr', hcut⟩ := (DnsEffect.Responder.Store.cut_of_effect MI s z x a o).mp h
  rw [hzr, ok.injEq] at hzr'; subst hzr'
  cases o with
  | none => rfl
  | some b =>
    exfalso
    obtain ⟨⟨hj, y, _hcc⟩, -⟩ := DnsResponderStore.cut_of_walk MI hlaw hgw z x a n
      rest hv hx _ _ _ (origin_at MI (hg.toW MI none) z.val hzl') hcut (by simp) (fun _ j hj => by simp at hj) b rfl
    have hy := _hcc.rr; have hyz := _hcc.zone_eq; have hyk := _hcc.kind_ns
    have hyb := _hcc.below_origin; have hyne := _hcc.ne_origin; have hny := _hcc.above_name
    have hm : y ∈ zoneRRs MI s z.val :=
      (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨b.val, hj, by rw [hyz], hy⟩
    have hns : y.type.val = Dns.RRType.ns := by
      obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
      rw [hty, DnsResponderStore.fin16_val, hyk, DnsResponderStore.NS_val]; rfl
    have hcov := (DnsResponderStore.cutsOf_source
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl')).1.origin (zoneRRs MI s z.val)).cover
    obtain ⟨c, hcm, hyc⟩ := hcov y hm hns hyb hyne
    exact hc.2 c hcm (DnsResponderStore.below_trans hny hyc)

/-! ## Passes that leave the answer section as it is

The referral and the additional addresses add rows after the answer section
only: `AInv` is `Inv` with the answer section's RRs fixed. -/

/-- The rows `L` a reply stands for, with the answer section `A`: built,
from the zones, open after `ph`. -/
structure AInvRows (MI : responder.Memory M Z R B O S X) (held : List Dns.RR) (ph : responder.resolve.Part)
    (A : List Dns.RR) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (L : Secs) :
    Prop where
  built : Built MI s rp L
  allFrom : AllFrom held L
  isOpen : L.Open ph
  an : L.an = A

/-- `Inv` with the RRs of the answer section `A`. -/
structure AInv (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (ph : responder.resolve.Part) (A : List Dns.RR) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) : Prop where
  good : DnsResponderStore.StoreGood MI config s
  data : (dataOf MI s).held = held
  rows : ∃ L, AInvRows MI held ph A s rp L

theorem AInv.ofRows {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (g : DnsResponderStore.StoreGood MI config s)
    (d : (dataOf MI s).held = held) {L : Secs} (r : AInvRows MI held ph A s rp L) :
    AInv MI config held ph A s rp :=
  { good := g, data := d, rows := ⟨L, r⟩ }

/-- A reply with no record yet. -/
theorem AInv.start {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (good : DnsResponderStore.StoreGood MI config s) (empty : Built MI s rp Secs.empty) :
    AInv MI config (dataOf MI s).held .Answer [] s rp :=
  .ofRows good rfl { built := empty, allFrom := by simp [AllFrom, Secs.all, Secs.empty], isOpen := ⟨rfl, rfl, rfl⟩, an := rfl }

theorem AInv.mono {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {p q : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AInv MI config held p A s rp) (hpq : rank p ≤ rank q) :
    AInv MI config held q A s rp := by
  obtain ⟨L, r⟩ := h.rows
  exact AInv.ofRows h.good h.data
    { built := r.built, allFrom := r.allFrom, isOpen := open_mono r.isOpen hpq, an := r.an }

theorem AInv.head {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AInv MI config held ph A s rp) (c : U16) (a b : Bool) :
    AInv MI config held ph A s { rp with rcode := c, aa := a, blocked := b } := by
  obtain ⟨L, r⟩ := h.rows
  exact AInv.ofRows h.good h.data
    { built := r.built.withHead rfl rfl rfl rfl rfl rfl, allFrom := r.allFrom, isOpen := r.isOpen, an := r.an }

theorem AInv.toInv {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AInv MI config held ph A s rp) : Inv MI config held ph s rp :=
  Inv.ofFields fun f => by
    cases f with
    | good => exact h.good
    | data => exact h.data
    | rows => obtain ⟨L, r⟩ := h.rows; exact ⟨L, { built := r.built, allFrom := r.allFrom, isOpen := r.isOpen }⟩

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
  have hg := hI.good; have hd := hI.data
  obtain ⟨L, rows⟩ := hI.rows
  have hb := rows.built; have hf := rows.allFrom; have ho := rows.isOpen; have ha := rows.an
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := add_moves MI hlaw s rp part i owner rp.staged.val le_rfl Ls hLs h
  obtain ⟨hg', hd'⟩ := keeps_good MI hmv.keeps hg
  have hAB17 := add_built MI hlaw hg rp L part i owner m hi hb (open_mono ho hph) hown h
  have e1 := hAB17.rcode; have e2 := hAB17.aa; have e3 := hAB17.blocked; have hadd := hAB17.on_ok
  refine {
    moves := hmv, rcode := e1, aa := e2, blocked := e3, on_ok := fun d hdd => ?_ }
  obtain ⟨hil, y, hAA19⟩ := hadd d hdd; have hy := hAA19.rr
  have hb' : Built MI s' rp' (L.add part { y with «name» := ownerName owner y.name m }) := hAA19.built
  refine ⟨AInv.ofRows hg' (by rw [hd', hd]) {
    built := hb',
    allFrom := allFrom_add hf ?_ (addrRow_type hk hil hy _),
    isOpen := open_add _ (open_mono ho hph),
    an := by rw [add_an L part hpart, ha] }, trivial⟩
  have hyh := held_of_row MI s i.val hil hy
  rw [hd] at hyh
  exact Or.inl ⟨y, hyh, rfl⟩

theorem addresses_of_walk_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} (t : Usize) (six : Bool) (cls : U16)
    (part : responder.resolve.Part) (hpart : 1 ≤ rank part) :
    ∀ ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      AInv MI config held ph A s rp → rank ph ≤ rank part →
      DnsEffect.Responder.Resolve.AddressesOf.Walk MI t six cls part s rp i r s' rp' →
      SameHead rp rp' ∧ (r = .Ok () → AInv MI config held part A s' rp') := by
  intro ph s rp i r s' rp' hI hph w
  revert hI hph
  induction w generalizing ph with
  | done past => intro hI hph; exact ⟨SameHead.refl _, fun _ => hI.mono hph⟩
  | pass at_ step rest ih => intro hI hph; exact ih ph hI hph
  | present at_ rrset record inReply step rest ih => intro hI hph; exact ih ph hI hph
  | @added s s1 s' rp rp1 rp' i i1 d row res at_ rrset record add step rest ih =>
    intro hI hph
    cases at_ with
    | wanted lt read wanted octets view owner usable =>
      have _hadd := add_ainv MI hlaw hI part hph hpart i .Own [] lt (fun a l h => by cases h)
        (addrRow_of_test MI hlaw hI.good part i lt read wanted) add
      obtain ⟨I1, -⟩ := _hadd.on_ok _ rfl
      obtain ⟨hs, hr⟩ := ih part I1 le_rfl
      exact ⟨SameHead.trans ⟨_hadd.rcode, _hadd.aa, _hadd.blocked⟩ hs, hr⟩
  | @full s s1 rp rp1 i row at_ rrset record add =>
    intro hI hph
    cases at_ with
    | wanted lt read wanted octets view owner usable =>
      have _hadd := add_ainv MI hlaw hI part hph hpart i .Own [] lt (fun a l h => by cases h)
        (addrRow_of_test MI hlaw hI.good part i lt read wanted) add
      exact ⟨⟨_hadd.rcode, _hadd.aa, _hadd.blocked⟩, fun h => by cases h⟩

theorem addresses_of_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (t : Usize) (six : Bool) (cls : U16) (glue : Bool) (hph : rank ph ≤ rank (addrPart glue)) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → AInv MI config held (addrPart glue) A s' rp') :=
  addresses_of_walk_ainv MI hlaw t six cls (addrPart glue) (by unfold addrPart; split <;> simp [rank])
    ph s rp 0#usize r s' rp' hI hph ((DnsEffect.Responder.Resolve.addresses_of_effect MI s rp t six cls glue r s' rp').mp h)

/-- `addresses`' walk keeps `AInv`. -/
theorem addresses_walk_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {start : Usize} (upto : Usize) (pick : responder.resolve.Pick) :
    ∀ ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (n : Usize) r s' rp',
      AInv MI config held ph A s rp → rank ph ≤ rank (pickPart pick) →
      DnsEffect.Responder.Resolve.Addresses.Walk MI start upto pick s rp n r s' rp' →
      SameHead rp rp' ∧ (r = .Ok () → AInv MI config held (pickPart pick) A s' rp') := by
  intro ph s rp n r s' rp' hI hph w
  revert hI hph
  induction w generalizing ph with
  | done past => intro hI hph; exact ⟨SameHead.refl _, fun _ => hI.mono hph⟩
  | noTarget at_ step rest ih => intro hI hph; exact ih ph hI hph
  | notTaken at_ notTaken step rest ih => intro hI hph; exact ih ph hI hph
  | taken at_ taken fresh addrs step rest ih =>
    intro hI hph
    obtain ⟨hs1, hI1⟩ := addresses_of_ainv MI hlaw hI _ _ _ _ (by rw [addrPart_glueOf]; exact hph) addrs
    have I1 := hI1 rfl
    rw [addrPart_glueOf] at I1
    obtain ⟨hs, hr⟩ := ih _ I1 le_rfl
    exact ⟨hs1.trans hs, hr⟩
  | full at_ taken fresh addrs =>
    intro hI hph
    obtain ⟨hs1, -⟩ := addresses_of_ainv MI hlaw hI _ _ _ _ (by rw [addrPart_glueOf]; exact hph) addrs
    exact ⟨hs1, fun h => by cases h⟩

theorem addresses_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (fr upto : Usize) (pick : responder.resolve.Pick) (hph : rank ph ≤ rank (pickPart pick)) {r s' rp'}
    (h : responder.resolve.Server.addresses MI s rp fr upto pick = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → AInv MI config held (pickPart pick) A s' rp') :=
  addresses_walk_ainv MI hlaw upto pick ph s rp fr r s' rp' hI hph
    ((DnsEffect.Responder.Resolve.addresses_effect MI s rp fr upto pick r s' rp').mp h)

theorem additional_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → AInv MI config held .Extra A s' rp') := by
  rw [DnsEffect.Responder.Resolve.additional_eq] at h
  exact addresses_ainv MI hlaw hI _ _ .All (by cases ph <;> simp [rank, pickPart]) h

/-- `referral`'s walk keeps `AInv`: the NS records, then the glue and the
other addresses. -/
theorem referral_walk_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} (z owner : Usize) :
    ∀ ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      AInv MI config held ph A s rp → rank ph ≤ rank .Authority →
      DnsEffect.Responder.Resolve.Referral.Walk MI z owner s rp i r s' rp' →
      SameHead rp rp' ∧ (r = .Ok () → AInv MI config held .Extra A s' rp') := by
  intro ph s rp i r s' rp' hI hph w
  revert hI hph
  induction w generalizing ph with
  | pass cut step rest ih => intro hI hph; exact ih ph hI hph
  | @added s s1 s' rp rp1 rp' i i1 d row res cut add step rest ih =>
    intro hI hph
    cases cut with
    | ns lt read isNs octets owned =>
      have _hadd := add_ainv MI hlaw hI .Authority hph (by simp [rank]) i .Own [] lt
        (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) add
      obtain ⟨I1, -⟩ := _hadd.on_ok _ rfl
      obtain ⟨hs, hr⟩ := ih .Authority I1 le_rfl
      exact ⟨SameHead.trans ⟨_hadd.rcode, _hadd.aa, _hadd.blocked⟩ hs, hr⟩
  | @full s s1 rp rp1 i row cut add =>
    intro hI hph
    cases cut with
    | ns lt read isNs octets owned =>
      have _hadd := add_ainv MI hlaw hI .Authority hph (by simp [rank]) i .Own [] lt
        (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) add
      exact ⟨⟨_hadd.rcode, _hadd.aa, _hadd.blocked⟩, fun h => by cases h⟩
  | glueFull past stop_ glue =>
    intro hI hph
    obtain ⟨hs1, -⟩ := addresses_ainv MI hlaw hI _ _ .Glue (by cases ph <;> simp_all [rank, pickPart]) glue
    exact ⟨hs1, fun h => by cases h⟩
  | tail past stop_ glue others =>
    intro hI hph
    obtain ⟨hs1, hI1⟩ := addresses_ainv MI hlaw hI _ _ .Glue (by cases ph <;> simp_all [rank, pickPart]) glue
    obtain ⟨hs2, hI2⟩ := addresses_ainv MI hlaw (hI1 rfl) _ _ .NotGlue (by simp [rank, pickPart]) others
    exact ⟨hs1.trans hs2, hI2⟩

theorem referral_ainv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (hph : rank ph ≤ rank .Authority) (z cut : Usize) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    rp'.rcode = responder.write.NOERROR ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
      (r = .Ok () → AInv MI config held .Extra A s' rp') := by
  cases (DnsEffect.Responder.Resolve.referral_effect MI s rp z cut r s' rp').mp h with
  | mk read walk =>
    have hI' : AInv MI config held ph A s { rp with rcode := responder.write.NOERROR } :=
      hI.head responder.write.NOERROR rp.aa rp.blocked
    obtain ⟨⟨e1, e2, e3⟩, hr⟩ := referral_walk_ainv MI hlaw z _ ph s _ 0#usize r s' rp' hI' hph walk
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
  have hg := hI.good; have hd := hI.data
  obtain ⟨L, rows⟩ := hI.rows
  have hb := rows.built; have hf := rows.allFrom; have ho := rows.isOpen; have ha := rows.an
  have ho' : L.Open .Authority := open_mono ho hph
  obtain ⟨hg0, he0⟩ := ho'
  obtain ⟨hzl, hzr⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) z hz
  obtain ⟨rs, _hs⟩ := (hg.zoneRowsOk z.val hzl).soa
  have hrs := _hs.row_eq; have hrz := _hs.zone_eq; have hrk := _hs.kind_soa
  have hsoa : ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val < s.records_len.val := by
    have := (List.getElem?_eq_some_iff.mp hrs).1
    rw [DnsResponderStore.recordRows_length MI (hg.toW MI none)] at this; exact this
  cases (DnsEffect.Responder.Resolve.negative_effect MI s rp z rcode r s' rp').mp h with
  | full soa add => cases hr
  | @added zr row minimum d n s1 s2 rp1 r1 b soa h1 fits last readRow put =>
    cases soa with
    | mk zone read octets dfits dlast readMinimum =>
      rw [hzr, ok.injEq] at zone; subst zone
      have hb' : Built MI s { rp with rcode := rcode } L := hb.withHead rfl rfl rfl rfl rfl rfl
      have hAB18 := add_built MI hlaw hg { rp with rcode := rcode } L .Authority _ .Own [] hsoa hb'
        ⟨hg0, he0⟩ (fun a l h => by cases h) h1
      have e1 := hAB18.rcode; have e2 := hAB18.aa; have e3 := hAB18.blocked; have hadd := hAB18.on_ok
      obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s
      obtain ⟨hm1, -⟩ := add_moves MI hlaw s { rp with rcode := rcode } .Authority _ .Own 0 (Nat.zero_le _) Ls1 hLs1 h1
      obtain ⟨hil, y, hAA20⟩ := hadd _ rfl; have hy := hAA20.rr
      have hb1 : Built MI s1 rp' (L.add .Authority { y with «name» := ownerName .Own y.name [] }) :=
        hAA20.built
      have hbN : Built MI s1 rp' { L with ns := L.ns ++ [{ y with «name» := y.name }] } := by
        have := hb1; simp only [Secs.add] at this; exact this
      have hb2 := built_ttl MI hlaw hbN hg0 he0 n last _ readRow put
      have hk2 := put_keeps MI hlaw s1 n _ 0 put
      obtain ⟨hg2, hd2⟩ := keeps_good MI (hm1.keeps.trans hk2) hg
      have hyh := held_of_row MI s _ hil hy
      have hty : y.type.val = Dns.RRType.soa := by
        obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
        have : (recordRows MI s)[((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val]'hil = rs :=
          Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hrs)
        rw [hty, DnsResponderStore.fin16_val, this]; exact hrk
      refine ⟨AInv.ofRows hg2 (by rw [hd2, hd])
        { built := hb2, allFrom := allFrom_ns ?_ ?_, isOpen := ⟨hg0, he0⟩, an := ha }, e1, e2, e3⟩
      · exact ⟨fun x hx => hf.1 x (by simpa [Secs.all] using hx), fun x hx => hf.2 x (by simpa using hx)⟩
      · rw [hd] at hyh
        have hle := soa_ttl_le_soaTtl MI hlaw hg hsoa hil hy read minimum
        exact Or.inr (Or.inl ⟨y, by tauto⟩)

end DnsResponderLookupNegative
