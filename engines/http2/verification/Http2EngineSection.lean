import Http2EngineLength

/-! # The section checks: lemmas toward `section_valid`

The second test of the spec's `classify` is
`HttpSemantics.sectionValid .http2 site (fun _ => false) (fun _ => false)
(fs.map semanticField)` (RFC 9113 sections 8.2.2 and 8.3). The engine's
`fields::section_valid` makes it in parts. This file proves the parts
against the shared HTTP semantics, on `semanticField` of the field list the
octets and lengths stand for (`fieldsOf`):
- `pseudo_first_spec`: `pseudoOrder false` (RFC 9113 section 8.3);
- `pseudo_unique_spec`: `pseudoUnique` (RFC 9113 section 8.3);
- `te_valid_spec`: `teValid` (RFC 9113 section 8.2.2);
- `names_allowed_spec`: no connection-specific field and only the
  pseudo-header fields of the site (RFC 9113 sections 8.2.2 and 8.3);
- `response_pseudo_spec`: `responsePseudo` (RFC 9113 section 8.3.2);
- `fieldValid_received`: `fieldValid` implies the mandatory receiver
  checks `receivedField .http2` (RFC 9113 section 8.2.1);
- `section_valid_response` and `section_valid_trailers`: `section_valid`
  is `sectionValid .http2` on those sites; `section_valid_request` reduces
  the request site to `request_pseudo`, which `Http2EngineUri` proves (the URI
  grammar of RFC 3986).

A field of `fieldsOf` seen through `semanticField` is its two octet ranges
(`semanticField_fieldAt`), so the shared definitions read engine octets
directly.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineClassify Http2EngineLength

namespace Http2EngineSection

/-! ## Engine octets as the shared semantics read them -/

theorem sem_octet (x : U8) : (⟨(octet x).toBitVec⟩ : U8) = x := by
  apply UScalar.eq_of_val_eq
  rw [u8_mk_val]
  simp [octet]

theorem byte_octet (x : U8) : Wire.byte (octet x).toNat = x := by
  rw [octet_toNat]; exact Wire.byte_val_self x

theorem octet_byte (b : UInt8) : octet (Wire.byte b.toNat) = b := by
  apply UInt8.toNat_inj.mp
  rw [octet_toNat, Wire.byte_val]
  exact Nat.mod_eq_of_lt b.toNat_lt

theorem map_sem_octet (l : List U8) : (l.map octet).map (fun b => (⟨b.toBitVec⟩ : U8)) = l := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro x _
  exact sem_octet x

/-- A field of `fieldsOf` through `semanticField`: its two octet ranges. -/
theorem semanticField_fieldAt (o : Slice U8) (s ne ve : Nat) :
    Http2Spec.Interface.semanticField (fieldAt o s ne ve) = ⟨seg o s ne, seg o ne ve⟩ := by
  simp only [Http2Spec.Interface.semanticField, fieldAt, map_sem_octet]

/-- The shared `ascii` is the spec's `ascii` read as engine octets. -/
theorem ascii_eq (s : String) :
    HttpSemantics.ascii s = (Http2Spec.Interface.ascii s).map (fun b => Wire.byte b.toNat) := rfl

/-- Comparing octets with a word through `octet`, or directly. -/
theorem octets_beq (l : List U8) (s : String) :
    (l.map octet == Http2Spec.Interface.ascii s) = (l == HttpSemantics.ascii s) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ascii_eq]
  constructor
  · intro h; rw [← h, List.map_map]
    conv => lhs; rw [← List.map_id l]
    apply List.map_congr_left
    intro x _; exact (byte_octet x).symm
  · intro h; rw [h, List.map_map]
    conv => rhs; rw [← List.map_id (Http2Spec.Interface.ascii s)]
    apply List.map_congr_left
    intro b _; exact octet_byte b

/-- A word's text, as shared-semantics octets, is its row of `WORDS`. -/
theorem ascii_row (w : fictionet_engine_http2.fields.Word) (at0 len : Usize)
    (htext : (wseg at0.val (at0.val + len.val)).map octet = Http2Spec.Interface.ascii (wordText w)) :
    HttpSemantics.ascii (wordText w) = wseg at0.val (at0.val + len.val) := by
  rw [ascii_eq, ← htext, List.map_map]
  conv => rhs; rw [← List.map_id (wseg at0.val (at0.val + len.val))]
  apply List.map_congr_left
  intro x _; exact byte_octet x

/-- `is` in the shared semantics' terms. -/
theorem is_sem (o : Slice U8) (a b : Usize) (w : fictionet_engine_http2.fields.Word)
    (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.is o a b w =
      ok (seg o a.val b.val == HttpSemantics.ascii (wordText w)) := by
  rw [is_spec o a b w hab hb, octets_beq]

theorem pseudo_sem (o : Slice U8) (f : fictionet_engine_http2.fields.Bounds)
    (h1 : f.start.val ≤ f.name_end.val) (h2 : f.name_end.val ≤ o.val.length) :
    fictionet_engine_http2.fields.pseudo o f =
      ok (HttpSemantics.pseudo (seg o f.start.val f.name_end.val)) := by
  unfold fictionet_engine_http2.fields.pseudo HttpSemantics.pseudo
  by_cases he : f.start = f.name_end
  · simp only [he, ↓reduceIte, seg_nil o _ _ le_rfl]
    rfl
  · have hlt : f.start.val < f.name_end.val := by
      have : f.start.val ≠ f.name_end.val := fun h => he (UScalar.eq_of_val_eq h)
      omega
    simp only [he, ↓reduceIte, sindex_ok o f.start (by omega), bind_ok,
      seg_cons o _ _ hlt h2, List.head?_cons]
    simp only [Option.some_beq_some, ok.injEq]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h; rw [h]; rfl

/-! ## Case folding -/

theorem lower_spec (x : U8) :
    fictionet_engine_http2.fields.lower x = ok (HttpSemantics.lowerByte x) := by
  unfold fictionet_engine_http2.fields.lower HttpSemantics.lowerByte HttpSemantics.upper
  rw [upper_spec]
  simp only [octet_toNat, bind_ok]
  by_cases hu : 65 ≤ x.val ∧ x.val ≤ 90
  · have hc : (decide (65 ≤ x.val) && decide (x.val ≤ 90)) = true := by simp [hu]
    simp only [hc, ↓reduceIte]
    obtain ⟨y, hy, hyv⟩ := scalar_add x 32#u8 (by simp only [UScalar.max_UScalarTy_U8_eq,
      U8.max_eq, show (32#u8 : U8).val = 32 from rfl]; omega)
    rw [hy]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [hyv, Wire.byte_val]
    simp only [show (32#u8 : U8).val = 32 from rfl]
    omega
  · have hc : (decide (65 ≤ x.val) && decide (x.val ≤ 90)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem same_loop_spec (o : Slice U8) (start at0 len : Usize)
    (ho : start.val + len.val ≤ o.val.length) (hw : at0.val + len.val ≤ 151) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n → k.val ≤ len.val →
      fictionet_engine_http2.fields.same_loop o start at0 len k =
        ok ((seg o (start.val + k.val) (start.val + len.val)).map HttpSemantics.lowerByte ==
          (wseg (at0.val + k.val) (at0.val + len.val)).map HttpSemantics.lowerByte) := by
  intro n
  induction n with
  | zero =>
    intro k hn hk
    rw [fictionet_engine_http2.fields.same_loop]
    have hlt : ¬ k < len := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte, seg_nil o _ _ (by omega : start.val + len.val ≤ start.val + k.val)]
    simp [wseg, show at0.val + len.val - (at0.val + k.val) = 0 by omega]
  | succ n ih =>
    intro k hn hk
    rw [fictionet_engine_http2.fields.same_loop]
    by_cases hlt : k < len
    · have hkv : k.val < len.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨i, hi, hiv⟩ := usize_add start k (by have := o.property; scalar_tac)
      obtain ⟨j, hj, hjv⟩ := usize_add at0 k (by have := len.hBounds; scalar_tac)
      have hiv' : i.val = start.val + k.val := by rw [hiv]
      have hjv' : j.val = at0.val + k.val := by rw [hjv]
      have hwb : at0.val + k.val < fictionet_engine_http2.fields.WORDS.val.length := by
        rw [words_length]; omega
      simp only [hlt, ↓reduceIte, hi, bind_ok, sindex_ok o i (by omega), hj,
        windex_ok j (by omega), lower_spec]
      rw [seg_cons o _ _ (by omega) ho, wseg_cons _ _ (by omega) hw, List.map_cons, List.map_cons,
        List.cons_beq_cons]
      simp only [hiv', hjv']
      by_cases he : HttpSemantics.lowerByte (o.val[start.val + k.val]) =
          HttpSemantics.lowerByte (fictionet_engine_http2.fields.WORDS.val[at0.val + k.val])
      · obtain ⟨k1, hk1, hk1v⟩ := usize_add k 1#usize (by have := len.hBounds; scalar_tac)
        have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; simp
        simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hk1, bind_ok,
          beq_self_eq_true, Bool.true_and]
        rw [ih k1 (by omega) (by omega), hk1v']
        simp only [Nat.add_assoc]
      · have hne : (HttpSemantics.lowerByte (o.val[start.val + k.val]) !=
            HttpSemantics.lowerByte (fictionet_engine_http2.fields.WORDS.val[at0.val + k.val])) =
              true := by simpa using he
        simp [hne, he]
    · have : k.val = len.val := by
        have := (UScalar.lt_equiv k len).not.mp hlt; omega
      simp only [hlt, ↓reduceIte, this, seg_nil o _ _ le_rfl]
      simp [wseg]

/-- `same` compares a range with a word after ASCII case folding, the
shared `sameName` (RFC 9110 section 5.1). -/
theorem same_spec (o : Slice U8) (a b : Usize) (w : fictionet_engine_http2.fields.Word)
    (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.same o a b w =
      ok (HttpSemantics.sameName (seg o a.val b.val) (HttpSemantics.ascii (wordText w))) := by
  obtain ⟨at0, len, hrow, hw, htext⟩ := row_spec w
  rw [ascii_row w at0 len htext]
  unfold fictionet_engine_http2.fields.same HttpSemantics.sameName HttpSemantics.lower
  obtain ⟨d, hd, hdv⟩ := usize_sub b a (by omega)
  have hdv' : d.val = b.val - a.val := by rw [hdv]
  simp only [hrow, bind_ok, hd]
  show (if (d != len) = true then ok false
    else fictionet_engine_http2.fields.same_loop o a at0 len 0#usize) = _
  by_cases hl : d = len
  · have hlv : b.val - a.val = len.val := by rw [← hdv', hl]
    simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [same_loop_spec o a at0 len (by omega) hw _ 0#usize le_rfl (by simp)]
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero,
      show a.val + len.val = b.val by omega]
  · have hlv : b.val - a.val ≠ len.val := fun h => hl (UScalar.eq_of_val_eq (by rw [hdv', h]))
    have hne : (d != len) = true := by simpa using hl
    simp only [hne, ↓reduceIte, ok.injEq]
    symm
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg List.length h
    rw [List.length_map, List.length_map, seg_length o _ _ hb, wseg,
      List.length_take, List.length_drop] at this
    have hwl := words_length
    simp at hwl this
    omega

/-- RFC 9110 section 7.6.1 and RFC 9113 section 8.2.2: the shared
`connectionSpecific`. -/
theorem connection_specific_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.connection_specific o a b =
      ok (HttpSemantics.connectionSpecific (seg o a.val b.val)) := by
  unfold fictionet_engine_http2.fields.connection_specific HttpSemantics.connectionSpecific
  simp only [same_spec o a b _ hab hb, bind_ok, wordText, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_assoc]

/-- The section of a `Site`. -/
def sectionOf : fictionet_engine_http2.fields.Site → HttpSemantics.Section
  | .Request => .request
  | .Response => .response
  | .Trailers => .trailers

/-- RFC 9113 sections 8.3.1 and 8.3.2: the shared `pseudoAllowed`. -/
theorem pseudo_allowed_spec (o : Slice U8) (a b : Usize) (site : fictionet_engine_http2.fields.Site)
    (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.pseudo_allowed o a b site =
      ok (HttpSemantics.pseudoAllowed (sectionOf site) (seg o a.val b.val)) := by
  unfold fictionet_engine_http2.fields.pseudo_allowed HttpSemantics.pseudoAllowed
  cases site <;> simp only [is_sem o a b _ hab hb, bind_ok, wordText, sectionOf, List.any_cons,
    List.any_nil, Bool.or_false, Bool.or_assoc]

/-! ## Loops over the fields -/

/-- The fields from octet `start` and length `i` on, through
`semanticField`. -/
def semFrom (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) (start i : Nat) :
    List HttpSemantics.Field :=
  (decode ((o.val.map octet).drop start)
    ((l.val.drop i).map fun x => (x.name.val, x.value.val))).map
      Http2Spec.Interface.semanticField

/-- The fields through `semanticField`. -/
def sems (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) : List HttpSemantics.Field :=
  (Http2EngineClassify.fieldsOf o l).map Http2Spec.Interface.semanticField

theorem sems_eq (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    sems o l = semFrom o l 0 0 := by
  simp [sems, semFrom, Http2EngineClassify.fieldsOf]

theorem semFrom_end (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) (start i : Nat)
    (h : l.val.length ≤ i) : semFrom o l start i = [] := by
  simp [semFrom, List.drop_of_length_le h, decode]

theorem semFrom_cons (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (start i ne ve : Nat) (hi : i < l.val.length)
    (hne : ne = start + min l.val[i].name.val (o.val.length - start))
    (hve : ve = ne + min l.val[i].value.val (o.val.length - ne)) :
    semFrom o l start i = ⟨seg o start ne, seg o ne ve⟩ :: semFrom o l ve (i + 1) := by
  simp only [semFrom]
  rw [List.drop_eq_getElem_cons hi, List.map_cons, decode_at o start ne ve _ _ _ hne hve,
    List.map_cons, semanticField_fieldAt]

/-- A loop that tests each field in turn and stops at the first that fails
decides `all` of the test over the fields. `step` is the loop's own
unfolding at one field. -/
theorem all_fields_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (p : HttpSemantics.Field → Bool) (loop : Usize → Usize → Result Bool)
    (stop : ∀ start i : Usize, l.val.length ≤ i.val → loop start i = ok true)
    (step : ∀ (start i : Usize) (f : fictionet_engine_http2.fields.Bounds) (i1 : Usize),
      start.val ≤ o.val.length → i.val < l.val.length →
      fictionet_engine_http2.fields.bounds o l start i = ok f → f.start = start →
      start.val ≤ f.name_end.val → f.name_end.val ≤ f.value_end.val →
      f.value_end.val ≤ o.val.length → i + 1#usize = ok i1 →
      loop start i = if p ⟨seg o start.val f.name_end.val, seg o f.name_end.val f.value_end.val⟩
        then loop f.value_end i1 else ok false) :
    ∀ (n : Nat) (start i : Usize), l.val.length - i.val ≤ n → start.val ≤ o.val.length →
      loop start i = ok ((semFrom o l start.val i.val).all p) := by
  intro n
  induction n with
  | zero =>
    intro start i hn hs
    rw [stop start i (by omega), semFrom_end o l _ _ (by omega)]
    rfl
  | succ n ih =>
    intro start i hn hs
    by_cases hi : i.val < l.val.length
    · obtain ⟨f, hf, hfs, hfn, hfv⟩ := bounds_spec o l start i hs hi
      obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by have := l.property; scalar_tac)
      have hi1v' : i1.val = i.val + 1 := by rw [hi1v]; simp
      have h1 : start.val ≤ f.name_end.val := by rw [hfn]; omega
      have h2 : f.name_end.val ≤ f.value_end.val := by rw [hfv]; omega
      have h3 : f.value_end.val ≤ o.val.length := by rw [hfv]; omega
      rw [step start i f i1 hs hi hf hfs h1 h2 h3 hi1,
        semFrom_cons o l start.val i.val f.name_end.val f.value_end.val hi hfn hfv, List.all_cons]
      by_cases hp : p ⟨seg o start.val f.name_end.val, seg o f.name_end.val f.value_end.val⟩
      · simp only [hp, ↓reduceIte, Bool.true_and]
        rw [ih f.value_end i1 (by omega) h3, hi1v']
      · simp only [Bool.not_eq_true] at hp
        simp [hp]
    · rw [stop start i (by omega), semFrom_end o l _ _ (by omega)]
      rfl

/-! ## `names_allowed` and `pseudo_first` -/

/-- The per-field test of the shared `sectionFields` that `fieldValid` does
not already make: no connection-specific field, and a pseudo-header field
only where the site allows it (no extension connection fields). -/
def nameAllowed (site : HttpSemantics.Section) (f : HttpSemantics.Field) : Bool :=
  !HttpSemantics.connectionSpecific f.name && !(fun _ => false) (HttpSemantics.lower f.name) &&
    (!HttpSemantics.pseudo f.name || HttpSemantics.pseudoAllowed site f.name)

/-- RFC 9113 sections 8.2.2 and 8.3: `names_allowed` is `all nameAllowed`. -/
theorem names_allowed_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (site : fictionet_engine_http2.fields.Site) :
    fictionet_engine_http2.fields.names_allowed o l site =
      ok ((sems o l).all (nameAllowed (sectionOf site))) := by
  unfold fictionet_engine_http2.fields.names_allowed
  rw [sems_eq]
  refine all_fields_spec o l _ (fun start i =>
    fictionet_engine_http2.fields.names_allowed_loop o l site start i) ?_ ?_ _ 0#usize 0#usize
    le_rfl (by simp)
  · intro start i h
    rw [fictionet_engine_http2.fields.names_allowed_loop]
    have hlt : ¬ i < Slice.len l := by
      intro hh; have := (UScalar.lt_equiv _ _).mp hh; simp at this; omega
    simp only [hlt, ↓reduceIte]
  · intro start i f i1 hs hi hf hfs h1 h2 h3 hi1
    rw [fictionet_engine_http2.fields.names_allowed_loop]
    have hlt : i < Slice.len l := (UScalar.lt_equiv _ _).mpr (by simpa using hi)
    have h1' : f.start.val ≤ f.name_end.val := by rw [hfs]; exact h1
    simp only [hlt, ↓reduceIte, hf, bind_ok, pseudo_sem o f h1' (by omega)]
    simp only [hfs, connection_specific_spec o start f.name_end h1 (by omega),
      pseudo_allowed_spec o start f.name_end site h1 (by omega), bind_ok, hi1, nameAllowed,
      Bool.not_false, Bool.and_true]
    by_cases hc : HttpSemantics.connectionSpecific (seg o start.val f.name_end.val) = true
    · simp [hc]
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      by_cases hp : HttpSemantics.pseudo (seg o start.val f.name_end.val) = true <;>
      by_cases ha : HttpSemantics.pseudoAllowed (sectionOf site) (seg o start.val f.name_end.val) =
        true <;> simp_all

theorem pseudo_first_loop_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    ∀ (n : Nat) (regular : Bool) (start i : Usize), l.val.length - i.val ≤ n →
      start.val ≤ o.val.length →
      fictionet_engine_http2.fields.pseudo_first_loop o l regular start i =
        ok (HttpSemantics.pseudoOrder regular (semFrom o l start.val i.val)) := by
  intro n
  induction n with
  | zero =>
    intro regular start i hn hs
    rw [fictionet_engine_http2.fields.pseudo_first_loop]
    have hlt : ¬ i < Slice.len l := by
      intro hh; have := (UScalar.lt_equiv _ _).mp hh; simp at this; omega
    simp only [hlt, ↓reduceIte, semFrom_end o l _ _ (by omega : l.val.length ≤ i.val)]
    rfl
  | succ n ih =>
    intro regular start i hn hs
    rw [fictionet_engine_http2.fields.pseudo_first_loop]
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := (UScalar.lt_equiv _ _).mpr (by simpa using hi)
      obtain ⟨f, hf, hfs, hfn, hfv⟩ := bounds_spec o l start i hs hi
      obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by have := l.property; scalar_tac)
      have hi1v' : i1.val = i.val + 1 := by rw [hi1v]; simp
      have h1 : f.start.val ≤ f.name_end.val := by rw [hfn, hfs]; omega
      have h3 : f.value_end.val ≤ o.val.length := by rw [hfv]; omega
      rw [semFrom_cons o l start.val i.val f.name_end.val f.value_end.val hi hfn hfv]
      simp only [hlt, ↓reduceIte, hf, bind_ok, pseudo_sem o f h1 (by omega), hfs,
        HttpSemantics.pseudoOrder]
      by_cases hp : HttpSemantics.pseudo (seg o start.val f.name_end.val) = true
      · cases regular with
        | true => simp [hp]
        | false =>
          simp only [hp, ↓reduceIte, Bool.false_eq_true, hi1, bind_ok, Bool.not_false,
            Bool.true_and]
          rw [ih false f.value_end i1 (by omega) h3, hi1v']
      · simp only [Bool.not_eq_true] at hp
        simp only [hp, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
        rw [ih true f.value_end i1 (by omega) h3, hi1v']
    · have hlt : ¬ i < Slice.len l := by
        intro hh; have := (UScalar.lt_equiv _ _).mp hh; simp at this; omega
      simp only [hlt, ↓reduceIte, semFrom_end o l _ _ (by omega : l.val.length ≤ i.val)]
      rfl

/-- RFC 9113 section 8.3: `pseudo_first` is the shared `pseudoOrder false`. -/
theorem pseudo_first_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    fictionet_engine_http2.fields.pseudo_first o l =
      ok (HttpSemantics.pseudoOrder false (sems o l)) := by
  unfold fictionet_engine_http2.fields.pseudo_first
  rw [sems_eq]
  exact pseudo_first_loop_spec o l _ false 0#usize 0#usize le_rfl (by simp)

/-! ## `pseudo_unique` -/

theorem named_loop_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    ∀ (n : Nat) (count start i : Usize), l.val.length - i.val ≤ n → start.val ≤ o.val.length →
      count.val ≤ i.val →
      ∃ c : Usize, fictionet_engine_http2.fields.named_loop o l a b count start i = ok c ∧
        c.val = count.val + ((semFrom o l start.val i.val).filter
          (fun f => f.name == seg o a.val b.val)).length := by
  intro n
  induction n with
  | zero =>
    intro count start i hn hs hc
    rw [fictionet_engine_http2.fields.named_loop]
    have hlt : ¬ i < Slice.len l := by
      intro hh; have := (UScalar.lt_equiv _ _).mp hh; simp at this; omega
    simp only [hlt, ↓reduceIte, semFrom_end o l _ _ (by omega : l.val.length ≤ i.val)]
    exact ⟨count, rfl, by simp⟩
  | succ n ih =>
    intro count start i hn hs hc
    rw [fictionet_engine_http2.fields.named_loop]
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := (UScalar.lt_equiv _ _).mpr (by simpa using hi)
      obtain ⟨f, hf, hfs, hfn, hfv⟩ := bounds_spec o l start i hs hi
      obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by have := l.property; scalar_tac)
      have hi1v' : i1.val = i.val + 1 := by rw [hi1v]; simp
      have h1 : f.start.val ≤ f.name_end.val := by rw [hfn, hfs]; omega
      have h3 : f.value_end.val ≤ o.val.length := by rw [hfv]; omega
      rw [semFrom_cons o l start.val i.val f.name_end.val f.value_end.val hi hfn hfv,
        List.filter_cons]
      have h1s : start.val ≤ f.name_end.val := by rw [← hfs]; exact h1
      simp only [hlt, ↓reduceIte, hf, bind_ok]
      simp only [hfs, same_octets_spec o start f.name_end a b h1s (by omega) hab hb, bind_ok]
      by_cases he : seg o start.val f.name_end.val = seg o a.val b.val
      · obtain ⟨c1, hc1, hc1v⟩ := usize_add count 1#usize (by have := l.property; scalar_tac)
        have hc1v' : c1.val = count.val + 1 := by rw [hc1v]; simp
        simp only [he, decide_true, ↓reduceIte, hc1, bind_ok, hi1, beq_self_eq_true,
          List.length_cons]
        obtain ⟨c, hcl, hcv⟩ := ih c1 f.value_end i1 (by omega) h3 (by omega)
        refine ⟨c, hcl, ?_⟩
        rw [hcv, hc1v', hi1v']; omega
      · have hne : (seg o start.val f.name_end.val == seg o a.val b.val) = false := by
          simpa using he
        simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok, hne]
        obtain ⟨c, hcl, hcv⟩ := ih count f.value_end i1 (by omega) h3 (by omega)
        refine ⟨c, hcl, ?_⟩
        rw [hcv, hi1v']
    · have hlt : ¬ i < Slice.len l := by
        intro hh; have := (UScalar.lt_equiv _ _).mp hh; simp at this; omega
      simp only [hlt, ↓reduceIte, semFrom_end o l _ _ (by omega : l.val.length ≤ i.val)]
      exact ⟨count, rfl, by simp⟩

/-- `named` counts the fields named exactly `o[a..b]`. -/
theorem named_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    ∃ c : Usize, fictionet_engine_http2.fields.named o l a b = ok c ∧
      c.val = ((sems o l).filter (fun f => f.name == seg o a.val b.val)).length := by
  unfold fictionet_engine_http2.fields.named
  obtain ⟨c, hc, hcv⟩ := named_loop_spec o l a b hab hb _ 0#usize 0#usize 0#usize le_rfl (by simp)
    (by simp)
  exact ⟨c, hc, by rw [hcv, sems_eq]; simp⟩

/-- `pseudoUnique` as a test of each field. -/
theorem pseudoUnique_eq (fs : List HttpSemantics.Field) :
    HttpSemantics.pseudoUnique fs = fs.all (fun f => !HttpSemantics.pseudo f.name ||
      ((fs.filter (fun g => g.name == f.name)).length == 1)) := by
  unfold HttpSemantics.pseudoUnique
  generalize hg : (fun n => (fs.filter (fun f => f.name == n)).length == 1) = g
  have : ∀ ks : List HttpSemantics.Field,
      ((ks.filter (fun f => HttpSemantics.pseudo f.name)).map (·.name)).all g =
        ks.all (fun f => !HttpSemantics.pseudo f.name || g f.name) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [List.filter_cons, List.all_cons]
      by_cases hp : HttpSemantics.pseudo k.name = true
      · simp only [hp, ↓reduceIte, List.map_cons, List.all_cons, ih, Bool.not_true,
          Bool.false_or]
      · simp only [Bool.not_eq_true] at hp
        simp only [hp, Bool.false_eq_true, ↓reduceIte, ih, Bool.not_false, Bool.true_or,
          Bool.true_and]
  rw [this, ← hg]

/-- RFC 9113 section 8.3: `pseudo_unique` is the shared `pseudoUnique`. -/
theorem pseudo_unique_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    fictionet_engine_http2.fields.pseudo_unique o l =
      ok (HttpSemantics.pseudoUnique (sems o l)) := by
  unfold fictionet_engine_http2.fields.pseudo_unique
  rw [pseudoUnique_eq]
  conv => rhs; arg 1; arg 1; rw [sems_eq]
  refine all_fields_spec o l _ (fun start i =>
    fictionet_engine_http2.fields.pseudo_unique_loop o l start i) ?_ ?_ _ 0#usize 0#usize
    le_rfl (by simp)
  · intro start i h
    rw [fictionet_engine_http2.fields.pseudo_unique_loop]
    have hlt : ¬ i < Slice.len l := by
      intro hh; have := (UScalar.lt_equiv _ _).mp hh; simp at this; omega
    simp only [hlt, ↓reduceIte]
  · intro start i f i1 hs hi hf hfs h1 h2 h3 hi1
    rw [fictionet_engine_http2.fields.pseudo_unique_loop]
    have hlt : i < Slice.len l := (UScalar.lt_equiv _ _).mpr (by simpa using hi)
    have h1' : f.start.val ≤ f.name_end.val := by rw [hfs]; exact h1
    simp only [hlt, ↓reduceIte, hf, bind_ok, pseudo_sem o f h1' (by omega)]
    simp only [hfs]
    by_cases hp : HttpSemantics.pseudo (seg o start.val f.name_end.val) = true
    · obtain ⟨c, hc, hcv⟩ := named_spec o l start f.name_end h1 (by omega)
      simp only [hp, ↓reduceIte, hc, bind_ok, Bool.not_true, Bool.false_or]
      by_cases h1c : c.val = 1
      · have hc1 : c = 1#usize := UScalar.eq_of_val_eq (by rw [h1c]; rfl)
        have : ((sems o l).filter (fun g => g.name == seg o start.val f.name_end.val)).length = 1 :=
          by rw [← hcv, h1c]
        simp only [hc1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok, this,
          beq_self_eq_true]
      · have hne : (c != 1#usize) = true := by
          simp only [bne_iff_ne, ne_eq]; intro hh; apply h1c; rw [hh]; rfl
        have : (((sems o l).filter (fun g => g.name == seg o start.val f.name_end.val)).length
            == 1) = false := by rw [← hcv]; simpa using h1c
        simp only [hne, ↓reduceIte, this, Bool.false_eq_true]
    · simp only [Bool.not_eq_true] at hp
      simp only [hp, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok, Bool.not_false, Bool.true_or]

/-! ## Trimmed values (RFC 9110 section 5.5) -/

theorem wsp_sem (x : U8) : fictionet_engine_http2.fields.wsp x = ok (HttpSemantics.wsp x) := by
  simp only [fictionet_engine_http2.fields.wsp, HttpSemantics.wsp, ok.injEq]
  rw [Bool.eq_iff_iff]
  simp [UScalar.eq_equiv]

theorem seg_snoc (o : Slice U8) (a b : Nat) (h : a < b) (hb : b ≤ o.val.length) :
    seg o a b = seg o a (b - 1) ++ [o.val[b - 1]'(by omega)] := by
  simp only [seg]
  rw [show b - a = (b - 1 - a) + 1 by omega, List.take_add_one, List.getElem?_drop,
    show a + (b - 1 - a) = b - 1 by omega, List.getElem?_eq_getElem (by omega)]
  rfl

theorem trim_front_loop_spec (o : Slice U8) (b : Usize) (hb : b.val ≤ o.val.length) :
    ∀ (n : Nat) (at0 : Usize), b.val - at0.val ≤ n → at0.val ≤ b.val →
      ∃ s : Usize, fictionet_engine_http2.fields.trim_front_loop o b at0 = ok s ∧
        at0.val ≤ s.val ∧ s.val ≤ b.val ∧
        seg o s.val b.val = (seg o at0.val b.val).dropWhile HttpSemantics.wsp := by
  intro n
  induction n with
  | zero =>
    intro at0 hn hab
    rw [fictionet_engine_http2.fields.trim_front_loop]
    have hlt : ¬ at0 < b := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨b, rfl, hab, le_rfl, ?_⟩
    rw [seg_nil o _ _ le_rfl, seg_nil o _ _ (by omega)]; rfl
  | succ n ih =>
    intro at0 hn hab
    rw [fictionet_engine_http2.fields.trim_front_loop]
    by_cases hlt : at0 < b
    · have hltv : at0.val < b.val := (UScalar.lt_equiv _ _).mp hlt
      simp only [hlt, ↓reduceIte, sindex_ok o at0 (by omega), bind_ok, wsp_sem]
      rw [seg_cons o _ _ hltv hb, List.dropWhile_cons]
      by_cases hw : HttpSemantics.wsp (o.val[at0.val]'(by omega)) = true
      · obtain ⟨a1, ha1, ha1v⟩ := usize_add at0 1#usize (by have := b.hBounds; scalar_tac)
        have ha1v' : a1.val = at0.val + 1 := by rw [ha1v]; simp
        simp only [hw, ↓reduceIte, ha1, bind_ok]
        obtain ⟨s, hs, h1, h2, h3⟩ := ih a1 (by omega) (by omega)
        rw [ha1v'] at h1 h3
        exact ⟨s, hs, by omega, h2, h3⟩
      · simp only [Bool.not_eq_true] at hw
        simp only [hw, Bool.false_eq_true, ↓reduceIte]
        refine ⟨at0, rfl, le_rfl, by omega, ?_⟩
        rw [seg_cons o _ _ hltv hb]
    · have hge : at0.val = b.val := by have := (UScalar.lt_equiv at0 b).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      refine ⟨b, rfl, by omega, le_rfl, ?_⟩
      rw [seg_nil o _ _ le_rfl, seg_nil o _ _ (by omega)]; rfl

theorem trim_back_loop_spec (o : Slice U8) (a : Usize) :
    ∀ (n : Nat) (t0 : Usize), t0.val - a.val ≤ n → a.val ≤ t0.val → t0.val ≤ o.val.length →
      ∃ t : Usize, fictionet_engine_http2.fields.trim_back_loop o a t0 = ok t ∧
        a.val ≤ t.val ∧ t.val ≤ t0.val ∧
        seg o a.val t.val = ((seg o a.val t0.val).reverse.dropWhile HttpSemantics.wsp).reverse := by
  intro n
  induction n with
  | zero =>
    intro t0 hn hab ht
    rw [fictionet_engine_http2.fields.trim_back_loop]
    have hlt : ¬ a < t0 := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨a, rfl, le_rfl, hab, ?_⟩
    rw [seg_nil o _ _ le_rfl, seg_nil o _ _ (by omega)]; rfl
  | succ n ih =>
    intro t0 hn hab ht
    rw [fictionet_engine_http2.fields.trim_back_loop]
    by_cases hlt : a < t0
    · have hltv : a.val < t0.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨p, hp, hpv⟩ := usize_sub t0 1#usize (by simp; omega)
      have hpv' : p.val = t0.val - 1 := by rw [hpv]; simp
      have hx : o.val[p.val]'(by omega) = o.val[t0.val - 1]'(by omega) := by simp only [hpv']
      simp only [hlt, ↓reduceIte, hp, bind_ok, sindex_ok o p (by omega), wsp_sem, hx]
      rw [seg_snoc o _ _ hltv ht, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.dropWhile_cons]
      by_cases hw : HttpSemantics.wsp (o.val[t0.val - 1]'(by omega)) = true
      · simp only [hw, ↓reduceIte]
        obtain ⟨t, htl, h1, h2, h3⟩ := ih p (by omega) (by omega) (by omega)
        rw [hpv'] at h2 h3
        exact ⟨t, htl, h1, by omega, h3⟩
      · simp only [Bool.not_eq_true] at hw
        simp only [hw, Bool.false_eq_true, ↓reduceIte]
        refine ⟨t0, rfl, by omega, le_rfl, ?_⟩
        rw [List.reverse_cons, List.reverse_reverse, ← seg_snoc o _ _ hltv ht]
    · have hge : a.val = t0.val := by have := (UScalar.lt_equiv a t0).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      refine ⟨a, rfl, le_rfl, by omega, ?_⟩
      rw [seg_nil o _ _ le_rfl, seg_nil o _ _ (by omega)]; rfl

/-- `trim` cuts the shared `trim` of a range. -/
theorem trim_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    ∃ s t : Usize, fictionet_engine_http2.fields.trim o a b = ok (s, t) ∧
      a.val ≤ s.val ∧ s.val ≤ t.val ∧ t.val ≤ b.val ∧
      seg o s.val t.val = HttpSemantics.trim (seg o a.val b.val) := by
  unfold fictionet_engine_http2.fields.trim fictionet_engine_http2.fields.trim_front
    fictionet_engine_http2.fields.trim_back
  obtain ⟨s, hs, h1, h2, h3⟩ := trim_front_loop_spec o b hb _ a le_rfl hab
  obtain ⟨t, ht, k1, k2, k3⟩ := trim_back_loop_spec o s _ b le_rfl h2 hb
  simp only [hs, ht, bind_ok]
  refine ⟨s, t, rfl, h1, k1, k2, ?_⟩
  rw [k3, h3]; rfl

/-- `evaluated` cuts the shared `evaluated` value of a field. -/
theorem evaluated_spec (o : Slice U8) (f : fictionet_engine_http2.fields.Bounds)
    (h1 : f.start.val ≤ f.name_end.val) (h2 : f.name_end.val ≤ f.value_end.val)
    (h3 : f.value_end.val ≤ o.val.length) :
    ∃ s t : Usize, fictionet_engine_http2.fields.evaluated o f = ok (s, t) ∧
      s.val ≤ t.val ∧ t.val ≤ o.val.length ∧
      seg o s.val t.val = HttpSemantics.evaluated
        ⟨seg o f.start.val f.name_end.val, seg o f.name_end.val f.value_end.val⟩ := by
  unfold fictionet_engine_http2.fields.evaluated HttpSemantics.evaluated
  rw [pseudo_sem o f h1 (by omega), bind_ok]
  by_cases hp : HttpSemantics.pseudo (seg o f.start.val f.name_end.val) = true
  · simp only [hp, ↓reduceIte]
    exact ⟨_, _, rfl, h2, h3, rfl⟩
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s, t, hst, k1, k2, k3, k4⟩ := trim_spec o f.name_end f.value_end h2 h3
    exact ⟨s, t, hst, k2, by omega, k4⟩

/-! ## `evaluated_one` and the response's `:status` -/

/-- What a `Found` says about a list of shared-semantics values. -/
def FoundSem (o : Slice U8) : fictionet_engine_http2.fields.Found → List HttpSemantics.Bytes → Prop
  | .Absent, vs => vs = []
  | .One a b, vs => a.val ≤ b.val ∧ b.val ≤ o.val.length ∧ vs = [seg o a.val b.val]
  | .Many, vs => 2 ≤ vs.length

theorem evaluated_one_loop_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (w : fictionet_engine_http2.fields.Word) :
    ∀ (n : Nat) (found : fictionet_engine_http2.fields.Found) (start i : Usize)
      (vs : List HttpSemantics.Bytes),
      l.val.length - i.val ≤ n → start.val ≤ o.val.length → FoundSem o found vs →
      ∃ r, fictionet_engine_http2.fields.evaluated_one_loop o l w found start i = ok r ∧
        FoundSem o r (vs ++ HttpSemantics.evaluatedValues (semFrom o l start.val i.val)
          (HttpSemantics.ascii (wordText w))) := by
  intro n
  induction n with
  | zero =>
    intro found start i vs hn hs hf
    rw [fictionet_engine_http2.fields.evaluated_one_loop]
    have hlt : ¬ i < Slice.len l := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    simp only [hlt, ↓reduceIte, semFrom_end o l _ _ (by omega : l.val.length ≤ i.val)]
    exact ⟨found, rfl, by simpa [HttpSemantics.evaluatedValues] using hf⟩
  | succ n ih =>
    intro found start i vs hn hs hf
    rw [fictionet_engine_http2.fields.evaluated_one_loop]
    by_cases hi : i.val < l.val.length
    · have hlt : i < Slice.len l := (UScalar.lt_equiv _ _).mpr (by simpa using hi)
      obtain ⟨f, hf', hfs, hfn, hfv⟩ := bounds_spec o l start i hs hi
      have h1 : f.start.val ≤ f.name_end.val := by rw [hfn, hfs]; omega
      have h2 : f.name_end.val ≤ f.value_end.val := by rw [hfv]; omega
      have h3 : f.value_end.val ≤ o.val.length := by rw [hfv]; omega
      obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by have := l.property; scalar_tac)
      have hi1v' : i1.val = i.val + 1 := by rw [hi1v]; simp
      rw [semFrom_cons o l start.val i.val f.name_end.val f.value_end.val hi hfn hfv]
      simp only [hlt, ↓reduceIte, hf', bind_ok, same_spec o f.start f.name_end w h1 (by omega)]
      have cont : ∀ (found1 : fictionet_engine_http2.fields.Found) (vs' : List HttpSemantics.Bytes),
          FoundSem o found1 vs' →
          ∃ r, fictionet_engine_http2.fields.evaluated_one_loop o l w found1 f.value_end i1 = ok r ∧
            FoundSem o r (vs' ++ HttpSemantics.evaluatedValues
              (semFrom o l f.value_end.val (i.val + 1)) (HttpSemantics.ascii (wordText w))) := by
        intro found1 vs' hfi
        have := ih found1 f.value_end i1 vs' (by omega) h3 hfi
        rwa [hi1v'] at this
      simp only [HttpSemantics.evaluatedValues, List.filter_cons]
      rw [← hfs]
      by_cases hb : HttpSemantics.sameName (seg o f.start.val f.name_end.val)
          (HttpSemantics.ascii (wordText w)) = true
      · obtain ⟨s, t, hst, k1, k2, k3⟩ := evaluated_spec o f h1 h2 h3
        simp only [hb, ↓reduceIte, hst, bind_ok, List.map_cons]
        rw [← k3]
        cases found with
        | Absent =>
          simp only [bind_ok, hi1]
          obtain ⟨r, hr, hri⟩ := cont _ _ (show FoundSem o (.One s t) [seg o s.val t.val] from
            ⟨k1, k2, rfl⟩)
          refine ⟨r, by simpa using hr, ?_⟩
          simp only [FoundSem] at hf
          subst hf
          simpa [HttpSemantics.evaluatedValues] using hri
        | One a b =>
          simp only [bind_ok, hi1]
          obtain ⟨_, _, hvs⟩ := hf
          obtain ⟨r, hr, hri⟩ := cont .Many (vs ++ [seg o s.val t.val])
            (by simp [FoundSem, hvs])
          refine ⟨r, by simpa using hr, ?_⟩
          simpa [HttpSemantics.evaluatedValues] using hri
        | Many =>
          simp only [bind_ok, hi1]
          obtain ⟨r, hr, hri⟩ := cont .Many (vs ++ [seg o s.val t.val])
            (by simp only [FoundSem] at hf ⊢; simp; omega)
          refine ⟨r, by simpa using hr, ?_⟩
          simpa [HttpSemantics.evaluatedValues] using hri
      · simp only [Bool.not_eq_true] at hb
        simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok, hi1]
        obtain ⟨r, hr, hri⟩ := cont found vs hf
        exact ⟨r, hr, by simpa [HttpSemantics.evaluatedValues] using hri⟩
    · have hlt : ¬ i < Slice.len l := by
        intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
      simp only [hlt, ↓reduceIte, semFrom_end o l _ _ (by omega : l.val.length ≤ i.val)]
      exact ⟨found, rfl, by simpa [HttpSemantics.evaluatedValues] using hf⟩

/-- `evaluated_one` tells the shared `evaluatedValues` of a word's name
apart: none, exactly one (where its octets are), or more. -/
theorem evaluated_one_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (w : fictionet_engine_http2.fields.Word) :
    ∃ r, fictionet_engine_http2.fields.evaluated_one o l w = ok r ∧
      FoundSem o r (HttpSemantics.evaluatedValues (sems o l) (HttpSemantics.ascii (wordText w))) := by
  unfold fictionet_engine_http2.fields.evaluated_one
  obtain ⟨r, hr, hri⟩ := evaluated_one_loop_spec o l w _ .Absent 0#usize 0#usize [] le_rfl
    (by simp) rfl
  exact ⟨r, hr, by rw [sems_eq]; simpa using hri⟩

/-- The shared `decimal` fold is `num` on digit strings. -/
theorem sem_fold (l : List U8) (hl : l.all isDigit = true) :
    ∀ acc, l.foldl (fun n b => 10 * n + (b.val - 48)) acc = num acc l := by
  induction l with
  | nil => intro acc; rfl
  | cons x l ih =>
    intro acc
    simp only [List.all_cons, Bool.and_eq_true] at hl
    have hx := digit_of x hl.1
    rw [List.foldl_cons, num_cons, ih hl.2]
    congr 1; omega

theorem digit_isDigit (x : U8) : HttpSemantics.digit x = isDigit x := by
  simp [HttpSemantics.digit, isDigit]

/-- The shared `decimal` and the H2 spec's `decimal` read the same number
from engine octets. -/
theorem sem_decimal (l : List U8) :
    HttpSemantics.decimal l = Http2Spec.Interface.decimal (l.map octet) := by
  rw [decimal_octets]
  unfold HttpSemantics.decimal
  have hd : l.all HttpSemantics.digit = l.all isDigit := by
    congr 1
  rw [hd]
  by_cases h : (!l.isEmpty && l.all isDigit) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [h.1, h.2, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_or,
      Bool.not_true, Bool.false_eq_true, sem_fold l h.2]
  · have h' : (l.isEmpty || !l.all isDigit) = true := by
      cases he : l.isEmpty <;> cases ha : l.all isDigit <;> simp_all
    simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte, h']

/-- RFC 9110 section 15 and RFC 9113 section 8.3.2: a status `statusOf`
accepts is exactly one the shared `parseStatus` reads, other than 101. -/
theorem statusOf_parse (s : List U8) :
    (statusOf (s.map octet) != 0) = (HttpSemantics.parseStatus s).any (fun n => n != 101) := by
  unfold statusOf HttpSemantics.parseStatus
  rw [← sem_decimal, List.length_map]
  rcases Option.eq_none_or_eq_some (HttpSemantics.decimal s) with hd | ⟨n, hd⟩
  · simp [hd]
  · simp only [hd]
    by_cases h3 : s.length = 3
    · simp only [h3, bne_self_eq_false, Bool.false_or, beq_self_eq_true, ↓reduceIte,
        Option.filter, HttpSemantics.statusValid]
      by_cases hr : 100 ≤ n ∧ n ≤ 599
      · have : (decide (100 ≤ n) && decide (n ≤ 599)) = true := by simp [hr]
        simp only [this, ↓reduceIte, Option.any_some]
        by_cases h1 : n = 101
        · simp [h1]
        · have : (decide (n < 100) || decide (599 < n) || n == 101) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
          simp only [this, Bool.false_eq_true, ↓reduceIte]
          have hn0 : n ≠ 0 := by omega
          rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; exact ⟨fun _ => h1, fun _ => hn0⟩
      · have : (decide (100 ≤ n) && decide (n ≤ 599)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have h2 : (decide (n < 100) || decide (599 < n) || n == 101) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
        simp [this, h2]
    · have : (s.length == 3) = false := by simpa using h3
      simp [h3, this]

/-- RFC 9113 section 8.3.2: `response_pseudo` is the shared
`responsePseudo`. -/
theorem response_pseudo_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    fictionet_engine_http2.fields.response_pseudo o l =
      ok (HttpSemantics.responsePseudo (sems o l)) := by
  unfold fictionet_engine_http2.fields.response_pseudo HttpSemantics.responsePseudo
  obtain ⟨r, hr, hri⟩ := evaluated_one_spec o l .Status
  simp only [wordText] at hri
  rw [hr, bind_ok]
  cases r with
  | Absent => simp only [FoundSem] at hri; rw [hri]
  | Many =>
    simp only [FoundSem] at hri
    generalize HttpSemantics.evaluatedValues (sems o l) (HttpSemantics.ascii ":status") = vs at hri ⊢
    rcases vs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hri
    · simp at hri
    · rfl
  | One a b =>
    obtain ⟨hab, hb, hvs⟩ := hri
    rw [hvs]
    obtain ⟨v, hv, hvv⟩ := status_spec o a b hab hb
    simp only [hv, bind_ok, ok.injEq]
    rw [← statusOf_parse, ← hvv]
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h hh; apply h; exact UScalar.eq_of_val_eq (by rw [hh]; rfl)
    · intro h hh; apply h; rw [hh]; rfl

/-! ## TE (RFC 9113 section 8.2.2) -/

/-- One member of a TE list, as the shared `teValid` accepts it: empty
after trimming, or "trailers" in any case. -/
def memberOk (p : HttpSemantics.Bytes) : Bool :=
  (HttpSemantics.trim p).isEmpty ||
    HttpSemantics.sameName (HttpSemantics.trim p) (HttpSemantics.ascii "trailers")

/-- Every member of a TE value (split at commas) is acceptable. -/
def membersOk (v : HttpSemantics.Bytes) : Bool := (v.splitOn (Wire.byte 44)).all memberOk

theorem seg_split (o : Slice U8) (a r b : Nat) (h1 : a ≤ r) (h2 : r ≤ b) :
    seg o a b = seg o a r ++ seg o r b := by
  simp only [seg]
  have hd : List.drop (r - a) (List.drop a o.val) = List.drop r o.val := by
    rw [List.drop_drop]; congr 1; omega
  rw [show b - a = (r - a) + (b - r) by omega, List.take_add, hd]

theorem seg_no_sep (o : Slice U8) (a r b : Nat) (sep : U8) (hf : FindsAt o a b sep r)
    (hb : b ≤ o.val.length) : ∀ x ∈ seg o a r, (x == sep) = false := by
  intro x hx
  obtain ⟨_, hrb, hne, _⟩ := hf
  rw [List.mem_iff_getElem] at hx
  obtain ⟨j, hj, hjx⟩ := hx
  have hl : (seg o a r).length = r - a := seg_length o a r (by omega)
  simp only [seg, List.getElem_take, List.getElem_drop] at hjx
  rw [← hjx]
  simp only [beq_eq_false_iff_ne]
  exact hne (a + j) (by omega) (by omega) (by omega)

theorem byte44 : Wire.byte 44 = 44#u8 := rfl

/-- The members of `o[at0..e]` when the first comma from `at0` is at `r`:
this member, then (past a comma) the members after it. -/
theorem members_split (o : Slice U8) (at0 r e : Nat) (he : e ≤ o.val.length)
    (hf : FindsAt o at0 e 44#u8 r) :
    membersOk (seg o at0 e) = (memberOk (seg o at0 r) &&
      (if r < e then membersOk (seg o (r + 1) e) else true)) := by
  have hf' := hf
  obtain ⟨har, hre, _, hsep⟩ := hf
  unfold membersOk
  rw [byte44, List.splitOn_eq_splitOnP]
  by_cases hlt : r < e
  · rw [seg_split o at0 r e har (by omega), seg_cons o r e hlt he,
      List.splitOnP_append_cons_of_forall_mem (seg_no_sep o _ _ _ _ hf' he)
        (o.val[r]'(by omega)) (by rw [hsep hlt (by omega)]; simp),
      List.all_cons]
    simp only [hlt, ↓reduceIte, List.splitOn_eq_splitOnP]
  · have hre' : r = e := by omega
    subst hre'
    rw [List.splitOnP_eq_singleton (seg_no_sep o _ _ _ _ hf' he)]
    simp

theorem te_members_loop_spec (o : Slice U8) (e : Usize) (he : e.val ≤ o.val.length)
    (hmax : o.val.length < Usize.max) :
    ∀ (n : Nat) (at0 : Usize), e.val - at0.val ≤ n → at0.val ≤ e.val →
      fictionet_engine_http2.fields.te_members_loop o e at0 =
        ok (membersOk (seg o at0.val e.val)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro at0 hn hae
    rw [fictionet_engine_http2.fields.te_members_loop]
    have hle : at0 ≤ e := (UScalar.le_equiv _ _).mpr hae
    obtain ⟨r, hr, hfr⟩ := find_spec o at0 e 44#u8 hae he
    have hfr' := hfr
    obtain ⟨har, hre, _, _⟩ := hfr
    obtain ⟨s, t, hst, k1, k2, k3, k4⟩ := trim_spec o at0 r har (by omega)
    obtain ⟨r1, hr1, hr1v⟩ := usize_add r 1#usize (by
      have : r.val < Usize.max := by omega
      scalar_tac)
    have hr1v' : r1.val = r.val + 1 := by rw [hr1v]; simp
    have hseg : (seg o s.val t.val).isEmpty = decide (s = t) := by
      have hl := seg_length o s.val t.val (by omega)
      by_cases h : s = t
      · rw [h, seg_nil o _ _ le_rfl]; simp
      · have hv : s.val ≠ t.val := fun hh => h (UScalar.eq_of_val_eq hh)
        have hne : seg o s.val t.val ≠ [] := by
          intro hh; rw [hh] at hl; simp at hl; omega
        simp [h, hne]
    have hpiece : memberOk (seg o at0.val r.val) =
        (decide (s = t) || HttpSemantics.sameName (seg o s.val t.val)
          (HttpSemantics.ascii "trailers")) := by
      rw [memberOk, ← k4, hseg]
    rw [members_split o at0.val r.val e.val he hfr', hpiece]
    simp only [hle, ↓reduceIte, hr, bind_ok, hst]
    change (do
        let b ← fictionet_engine_http2.fields.same o s t fictionet_engine_http2.fields.Word.Trailers
        if (s != t && decide ¬b = true) = true then ok false
        else do
          let at1 ← r + 1#usize
          fictionet_engine_http2.fields.te_members_loop o e at1) = _
    simp only [same_spec o s t _ k2 (by omega), wordText, bind_tc_ok]
    by_cases hs : s = t
    · simp only [hs, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hr1,
        bind_tc_ok, decide_true, Bool.true_or, Bool.true_and]
      by_cases hlt : r.val < e.val
      · rw [ih (e.val - r1.val) (by omega) r1 le_rfl (by omega), hr1v']; simp only [hlt, ↓reduceIte]
      · rw [fictionet_engine_http2.fields.te_members_loop]
        have hgt : ¬ r1 ≤ e := by
          intro h; have := (UScalar.le_equiv _ _).mp h; omega
        simp only [hgt, ↓reduceIte, hlt]
    · have hne : (s != t) = true := by simpa using hs
      by_cases hb : HttpSemantics.sameName (seg o s.val t.val) (HttpSemantics.ascii "trailers") = true
      · simp only [hne, hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hr1,
          bind_tc_ok, hs, decide_false, Bool.false_or, Bool.true_and, not_true_eq_false,
          decide_false]
        by_cases hlt : r.val < e.val
        · rw [ih (e.val - r1.val) (by omega) r1 le_rfl (by omega), hr1v']; simp only [hlt, ↓reduceIte]
        · rw [fictionet_engine_http2.fields.te_members_loop]
          have hgt : ¬ r1 ≤ e := by
            intro h; have := (UScalar.le_equiv _ _).mp h; omega
          simp only [hgt, ↓reduceIte, hlt]
      · simp only [Bool.not_eq_true] at hb
        simp [hne, hb, hs]

/-- RFC 9110 section 10.1.4 and RFC 9113 section 8.2.2: `te_members`
accepts exactly the TE values whose members the shared `teValid` accepts.
`hmax`: the octets are shorter than the largest `usize` (a Rust slice of
octets is at most `isize::MAX` long). -/
theorem te_members_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) (hmax : o.val.length < Usize.max) :
    fictionet_engine_http2.fields.te_members o a b = ok (membersOk (seg o a.val b.val)) := by
  unfold fictionet_engine_http2.fields.te_members
  exact te_members_loop_spec o b hb hmax _ a le_rfl hab

/-- The per-field test of TE. -/
def teField (request : Bool) (f : HttpSemantics.Field) : Bool :=
  !HttpSemantics.sameName f.name (HttpSemantics.ascii "te") ||
    (request && membersOk (HttpSemantics.evaluated f))

/-- `teValid` as a test of each field: every TE field is in a request and
lists only acceptable members. -/
theorem teValid_eq (site : HttpSemantics.Section) (fs : List HttpSemantics.Field) :
    HttpSemantics.teValid site fs = fs.all (teField (site == .request)) := by
  have h : fs.all (teField (site == .request)) =
      (HttpSemantics.evaluatedValues fs (HttpSemantics.ascii "te")).all
        (fun v => (site == .request) && membersOk v) := by
    unfold HttpSemantics.evaluatedValues
    rw [List.all_map, List.all_filter]
    rfl
  unfold HttpSemantics.teValid
  rw [h]
  generalize HttpSemantics.evaluatedValues fs (HttpSemantics.ascii "te") = L
  cases L with
  | nil => rfl
  | cons a rest =>
    show ((site == .request) && (a :: rest).all _) = _
    cases (site == .request)
    · simp
    · simp only [Bool.true_and, List.all_cons]; rfl

theorem te_valid_loop_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (request : Bool) (hmax : o.val.length < Usize.max) :
    fictionet_engine_http2.fields.te_valid_loop o l request 0#usize 0#usize =
      ok ((sems o l).all (teField request)) := by
  rw [sems_eq]
  refine all_fields_spec o l _ (fun start i =>
    fictionet_engine_http2.fields.te_valid_loop o l request start i) ?_ ?_ _ 0#usize 0#usize
    le_rfl (by simp)
  · intro start i h
    rw [fictionet_engine_http2.fields.te_valid_loop]
    have hlt : ¬ i < Slice.len l := by
      intro hh; have := (UScalar.lt_equiv _ _).mp hh; simp at this; omega
    simp only [hlt, ↓reduceIte]
  · intro start i f i1 hs hi hf hfs h1 h2 h3 hi1
    rw [fictionet_engine_http2.fields.te_valid_loop]
    have hlt : i < Slice.len l := (UScalar.lt_equiv _ _).mpr (by simpa using hi)
    have h1' : f.start.val ≤ f.name_end.val := by rw [hfs]; exact h1
    simp only [hlt, ↓reduceIte, hf, bind_ok, same_spec o f.start f.name_end _ h1' (by omega),
      wordText, teField]
    rw [hfs]
    by_cases hb : HttpSemantics.sameName (seg o start.val f.name_end.val)
        (HttpSemantics.ascii "te") = true
    · simp only [hb, ↓reduceIte, Bool.not_true, Bool.false_or]
      cases request with
      | false => simp
      | true =>
        obtain ⟨s, t, hst, k1, k2, k3⟩ := evaluated_spec o f h1' h2 h3
        rw [hfs] at k3
        simp only [↓reduceIte, hst, bind_ok, hi1]
        change (do
            let b1 ← fictionet_engine_http2.fields.te_members o s t
            if b1 = true then fictionet_engine_http2.fields.te_valid_loop o l true f.value_end i1
            else ok false) = _
        simp only [te_members_spec o s t k1 k2 hmax, k3, bind_tc_ok, Bool.true_and]
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok, Bool.not_false, Bool.true_or]

/-- RFC 9113 section 8.2.2: `te_valid` is the shared `teValid`. -/
theorem te_valid_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (site : fictionet_engine_http2.fields.Site) (hmax : o.val.length < Usize.max) :
    fictionet_engine_http2.fields.te_valid o l site =
      ok (HttpSemantics.teValid (sectionOf site) (sems o l)) := by
  unfold fictionet_engine_http2.fields.te_valid
  rw [teValid_eq]
  cases site <;> simp only [bind_ok, sectionOf] <;> rw [te_valid_loop_spec o l _ hmax] <;> rfl

/-! ## `fieldValid` makes the mandatory receiver checks -/

theorem pseudo_octets (l : List U8) :
    ((l.map octet).head? == some 58) = HttpSemantics.pseudo l := by
  unfold HttpSemantics.pseudo
  cases l with
  | nil => rfl
  | cons x rest =>
    simp only [List.map_cons, List.head?_cons, Option.some_beq_some, octet_beq]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    constructor
    · intro h; apply UScalar.eq_of_val_eq; rw [Wire.byte_val]; simpa using h
    · intro h; rw [h, Wire.byte_val]; rfl

theorem name_minimum (x : U8) (h : nameOctet (octet x) = true) :
    (33 ≤ x.val && x.val ≤ 126 && !HttpSemantics.upper x && x.val != 58) = true := by
  simp [nameOctet, tokenByte_nat, octet_toNat, tcharMark] at h
  simp only [HttpSemantics.upper, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    bne_iff_ne, ne_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem value_minimum (x : U8) (h : valueOctet (octet x) = true) :
    HttpSemantics.dangerous x = false := by
  simp only [valueOctet, octet_beq, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq, octet_toNat] at h
  simp only [HttpSemantics.dangerous, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  have : (9 : UInt8).toNat = 9 := rfl
  have : (127 : UInt8).toNat = 127 := rfl
  omega

theorem wsp_octet (x : U8) : (octet x == 32 || octet x == 9) = HttpSemantics.wsp x := by
  simp only [octet_beq, HttpSemantics.wsp]; rfl

/-- RFC 9113 section 8.2.1: a field `fieldValid` accepts passes the
mandatory receiver checks of the shared semantics. -/
theorem fieldValid_received (o : Slice U8) (s ne ve : Nat)
    (h : Http2Spec.Interface.fieldValid (fieldAt o s ne ve) = true) :
    HttpSemantics.receivedField .http2 ⟨seg o s ne, seg o ne ve⟩ = true := by
  have hp : Http2Spec.Interface.pseudo (fieldAt o s ne ve) = HttpSemantics.pseudo (seg o s ne) :=
    pseudo_octets _
  rw [fieldValid_eq] at h
  simp only [hp] at h
  simp only [fieldAt, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨_, hname⟩, hval⟩, hhead⟩, hlast⟩ := h
  simp only [HttpSemantics.receivedField, HttpSemantics.h2NameMinimum,
    HttpSemantics.h2ValueMinimum, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    apply name_minimum x
    rw [List.all_eq_true] at hname
    apply hname
    by_cases hps : HttpSemantics.pseudo (seg o s ne) = true
    · simp only [hps, ↓reduceIte] at hx ⊢
      rw [← List.map_drop]; exact List.mem_map_of_mem hx
    · simp only [Bool.not_eq_true] at hps
      simp only [hps, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      exact List.mem_map_of_mem hx
  · rw [List.any_eq_false]
    intro x hx
    rw [List.all_eq_true] at hval
    simpa using value_minimum x (hval _ (List.mem_map_of_mem hx))
  · cases hh : (seg o ne ve).head? with
    | none => rfl
    | some x =>
      rw [List.head?_map, hh] at hhead
      simpa [wsp_octet] using hhead
  · cases hh : (seg o ne ve).getLast? with
    | none => rfl
    | some x =>
      rw [List.getLast?_map, hh] at hlast
      simpa [wsp_octet] using hlast

theorem decode_received (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (hv : (Http2EngineClassify.fieldsOf o l).all Http2Spec.Interface.fieldValid = true) :
    (sems o l).all (HttpSemantics.receivedField .http2) = true := by
  rw [sems_eq]
  have key : ∀ (n : Nat) (start i : Nat), l.val.length - i ≤ n → start ≤ o.val.length →
      (decode ((o.val.map octet).drop start)
        ((l.val.drop i).map fun x => (x.name.val, x.value.val))).all
          Http2Spec.Interface.fieldValid = true →
      (semFrom o l start i).all (HttpSemantics.receivedField .http2) = true := by
    intro n
    induction n with
    | zero =>
      intro start i hn _ _
      rw [semFrom_end o l _ _ (by omega)]; rfl
    | succ n ih =>
      intro start i hn hs hall
      by_cases hi : i < l.val.length
      · have hne : start + min l.val[i].name.val (o.val.length - start) ≤ o.val.length := by omega
        rw [semFrom_cons o l start i _ _ hi rfl rfl, List.all_cons]
        rw [List.drop_eq_getElem_cons hi, List.map_cons, decode_at o start _ _ _ _ _ rfl rfl,
          List.all_cons, Bool.and_eq_true] at hall
        rw [fieldValid_received o _ _ _ hall.1, Bool.true_and]
        exact ih _ _ (by omega) (by omega) hall.2
      · rw [semFrom_end o l _ _ (by omega)]; rfl
  exact key _ 0 0 le_rfl (by simp) (by simpa [Http2EngineClassify.fieldsOf] using hv)

/-! ## `section_valid` -/

theorem ite_ok (c : Bool) (a : Result Bool) (x : Bool) (h : a = ok x) :
    (if c = true then a else ok false) = ok (c && x) := by
  cases c <;> simp [h]

theorem nameAllowed_eq (site : HttpSemantics.Section) :
    nameAllowed site = fun f => !HttpSemantics.connectionSpecific f.name &&
      (!HttpSemantics.pseudo f.name || HttpSemantics.pseudoAllowed site f.name) := by
  funext f
  simp [nameAllowed]

/-- The shared `sectionFields` for HTTP/2, without extension connection
fields, once every field passes the mandatory receiver checks. -/
theorem sectionFields_eq (site : HttpSemantics.Section) (fs : List HttpSemantics.Field)
    (hr : fs.all (HttpSemantics.receivedField .http2) = true) :
    HttpSemantics.sectionFields .http2 site (fun _ => false) fs =
      (HttpSemantics.pseudoOrder false fs && HttpSemantics.pseudoUnique fs &&
        HttpSemantics.teValid site fs && fs.all (nameAllowed site)) := by
  unfold HttpSemantics.sectionFields
  have e1 : (HttpSemantics.Version.http2 != HttpSemantics.Version.http1) = true := by decide
  have e2 : (HttpSemantics.Version.http2 != HttpSemantics.Version.http2) = false := by decide
  simp only [hr, e1, e2, Bool.true_and, Bool.false_or, Bool.not_false, Bool.and_assoc]
  rw [nameAllowed_eq]

theorem section_parts (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (site : fictionet_engine_http2.fields.Site) (hmax : o.val.length < Usize.max)
    (hv : (Http2EngineClassify.fieldsOf o l).all Http2Spec.Interface.fieldValid = true) :
    fictionet_engine_http2.fields.section_valid o l site =
      if HttpSemantics.sectionFields .http2 (sectionOf site) (fun _ => false) (sems o l) then
        (match site with
        | .Request => fictionet_engine_http2.fields.request_pseudo o l
        | .Response => fictionet_engine_http2.fields.response_pseudo o l
        | .Trailers => ok true)
      else ok false := by
  unfold fictionet_engine_http2.fields.section_valid
  rw [sectionFields_eq _ _ (decode_received o l hv), pseudo_first_spec, bind_ok,
    pseudo_unique_spec, bind_ok, te_valid_spec o l site hmax, bind_ok, names_allowed_spec,
    bind_ok]
  rfl

/-- RFC 9113 sections 8.2 and 8.3: on a response, `section_valid` is the
shared `sectionValid .http2 .response` with no extension fields, once the
fields pass `fieldValid` (`classify`'s first test). -/
theorem section_valid_response (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (hmax : o.val.length < Usize.max)
    (hv : (Http2EngineClassify.fieldsOf o l).all Http2Spec.Interface.fieldValid = true) :
    fictionet_engine_http2.fields.section_valid o l .Response =
      ok (HttpSemantics.sectionValid .http2 .response (fun _ => false) (fun _ => false)
        (sems o l)) := by
  rw [section_parts o l .Response hmax hv, response_pseudo_spec]
  unfold HttpSemantics.sectionValid
  simp only [sectionOf]
  exact ite_ok _ _ _ rfl

/-- On trailers, `section_valid` is the shared `sectionValid .http2
.trailers` with no extension fields. -/
theorem section_valid_trailers (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (hmax : o.val.length < Usize.max)
    (hv : (Http2EngineClassify.fieldsOf o l).all Http2Spec.Interface.fieldValid = true) :
    fictionet_engine_http2.fields.section_valid o l .Trailers =
      ok (HttpSemantics.sectionValid .http2 .trailers (fun _ => false) (fun _ => false)
        (sems o l)) := by
  rw [section_parts o l .Trailers hmax hv]
  unfold HttpSemantics.sectionValid
  simp only [sectionOf]
  exact ite_ok _ _ _ rfl

/-- On a request, `section_valid` is the shared `sectionFields` and then
`request_pseudo`. `Http2EngineUri.request_pseudo_spec` proves `request_pseudo` against
the shared `requestPseudo` (the URI grammar of RFC 3986). -/
theorem section_valid_request (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (hmax : o.val.length < Usize.max)
    (hv : (Http2EngineClassify.fieldsOf o l).all Http2Spec.Interface.fieldValid = true)
    (q : Bool) (hq : fictionet_engine_http2.fields.request_pseudo o l = ok q) :
    fictionet_engine_http2.fields.section_valid o l .Request =
      ok (HttpSemantics.sectionFields .http2 .request (fun _ => false) (sems o l) && q) := by
  rw [section_parts o l .Request hmax hv]
  simp only [sectionOf]
  exact ite_ok _ _ _ hq

#print axioms section_valid_response
#print axioms section_valid_trailers
#print axioms section_valid_request
#print axioms te_valid_spec
#print axioms te_members_loop_spec
#print axioms response_pseudo_spec
#print axioms pseudo_unique_spec
#print axioms lower_spec
#print axioms same_spec
#print axioms names_allowed_spec
#print axioms pseudo_first_spec

end Http2EngineSection
