import Http2EngineLength

/-! # The section checks: lemmas toward `section_valid`

The second test of the spec's `classify` is
`HttpSemantics.sectionValid .http2 site (fun _ => false) (fun _ => false)
(fs.map semanticField)` (RFC 9113 sections 8.2.2 and 8.3). The engine's
`fields::section_valid` makes it in parts. This file proves the parts
against the shared HTTP semantics, on `semanticField` of the field list the
octets and lengths stand for (`fieldsOf`):
- `pseudo_first_spec`: `pseudoOrder false` (RFC 9113 section 8.3);
- `names_allowed_spec`: no connection-specific field and only the
  pseudo-header fields of the site (RFC 9113 sections 8.2.2 and 8.3).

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

#print axioms pseudo_unique_spec
#print axioms lower_spec
#print axioms same_spec
#print axioms names_allowed_spec
#print axioms pseudo_first_spec

end Http2EngineSection
