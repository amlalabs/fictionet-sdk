import Asn1.Facts.Unique

section

set_option autoImplicit false

/-!
# What a sender encodes, a receiver decodes to the same value

* `enc_closed`: an encoding under the sender's complete schema `s.closed` is
  an encoding under the receiver's schema `s` (X.690 8.9.2, 8.15: closing a
  schema only lists the additions and assigns the open types; it never
  changes the encoding of a listed value).
* `encodes_decodes`: `Encodes s v b → Decodes s b v`.
* `roundtrip`: for every conforming encoder and decoder, what the encoder
  writes the decoder reads back as the same abstract value.
* `decoderCorrect_accepts_iff`, `decoderCorrect_value`: a conforming
  decoder accepts exactly the valid encodings, with their one meaning.
-/

namespace Asn1Spec

/-! ## Closing a schema keeps sameness -/

theorem closed_prim {s : Schema} {k : PrimKind} (hk : s.primKind = some k) : s.closed = s := by
  cases s <;> simp [Schema.primKind] at hk <;> rw [Schema.closed.eq_def]

theorem closed_openType (s : Schema) : (Schema.openType s).closed = .openType s.closed := by
  rw [Schema.closed]

theorem closed_sequence (fs : List (Schema × Presence)) (ext : Bool) :
    (Schema.sequence fs ext).closed = .sequence (fs.map (fun f => (f.1.closed, f.2))) false := by
  rw [Schema.closed]

theorem closed_set (fs : List (Schema × Presence)) :
    (Schema.set fs).closed = .set (fs.map (fun f => (f.1.closed, f.2))) := by
  rw [Schema.closed]

theorem closed_sequenceOf (s : Schema) (sz : SizeRange) :
    (Schema.sequenceOf s sz).closed = .sequenceOf s.closed sz := by
  rw [Schema.closed]

theorem closed_setOf (s : Schema) (sz : SizeRange) :
    (Schema.setOf s sz).closed = .setOf s.closed sz := by
  rw [Schema.closed]

theorem closed_choice (alts : List Schema) :
    (Schema.choice alts).closed = .choice (alts.map Schema.closed) := by
  rw [Schema.closed]

theorem closed_tagged (t : Tag) (m : TagMode) (s : Schema) :
    (Schema.tagged t m s).closed = .tagged t m s.closed := by
  rw [Schema.closed]

theorem sameItems_iff {s s' : Schema} (h : ∀ v w, SameValue s' v w ↔ SameValue s v w) :
    ∀ (vs ws : List Value), SameItems s' vs ws ↔ SameItems s vs ws
  | [], [] => ⟨fun _ => SameItems.nil, fun _ => SameItems.nil⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | v :: vs, w :: ws => by
    constructor
    · intro hh
      cases hh with
      | cons hv hl => exact SameItems.cons ((h v w).mp hv) ((sameItems_iff h vs ws).mp hl)
    · intro hh
      cases hh with
      | cons hv hl => exact SameItems.cons ((h v w).mpr hv) ((sameItems_iff h vs ws).mpr hl)

theorem sameFields_iff : ∀ (fs : List (Schema × Presence)),
    (∀ f, f ∈ fs → ∀ v w, SameValue f.1.closed v w ↔ SameValue f.1 v w) →
    ∀ (vs ws : List (Option Value)),
      SameFields (fs.map (fun f => (f.1.closed, f.2))) vs ws ↔ SameFields fs vs ws
  | [], _, vs, ws => by
    simp only [List.map_nil]
  | (s, p) :: fs, h, vs, ws => by
    have ih := sameFields_iff fs (fun f hf => h f (by simp [hf]))
    simp only [List.map_cons]
    constructor
    · intro hh
      cases hh with
      | none hl => exact SameFields.none ((ih _ _).mp hl)
      | some hv hl => exact SameFields.some ((h (s, p) (by simp) _ _).mp hv) ((ih _ _).mp hl)
    · intro hh
      cases hh with
      | none hl => exact SameFields.none ((ih _ _).mpr hl)
      | some hv hl => exact SameFields.some ((h (s, p) (by simp) _ _).mpr hv) ((ih _ _).mpr hl)

theorem sameValue_closed_aux : ∀ (k : Nat) (s : Schema), sizeOf s = k →
    ∀ v w, SameValue s.closed v w ↔ SameValue s v w := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro s hk
    have sub : ∀ s', sizeOf s' < sizeOf s → ∀ v w, SameValue s'.closed v w ↔ SameValue s' v w :=
      fun s' hs' => ih _ (by omega) s' rfl
    cases s with
    | openType s =>
      intro v w
      rw [closed_openType]
      constructor <;> intro hh <;> cases hh <;> exact SameValue.refl
    | sequence fs ext =>
      intro v w
      rw [closed_sequence]
      have hf := sameFields_iff fs (fun f hf => sub f.1 (sizeOf_field_lt_sequence ext hf))
      constructor
      · intro hh
        cases hh with
        | refl => exact SameValue.refl
        | sequence hs => exact SameValue.sequence ((hf _ _).mp hs)
      · intro hh
        cases hh with
        | refl => exact SameValue.refl
        | sequence hs => exact SameValue.sequence ((hf _ _).mpr hs)
    | set fs =>
      intro v w
      rw [closed_set]
      have hf := sameFields_iff fs (fun f hf => sub f.1 (sizeOf_field_lt_set hf))
      constructor
      · intro hh
        cases hh with
        | refl => exact SameValue.refl
        | set hs => exact SameValue.set ((hf _ _).mp hs)
      · intro hh
        cases hh with
        | refl => exact SameValue.refl
        | set hs => exact SameValue.set ((hf _ _).mpr hs)
    | sequenceOf s sz =>
      intro v w
      rw [closed_sequenceOf]
      have hi := sameItems_iff (sub s (by simp only [Schema.sequenceOf.sizeOf_spec]; omega))
      constructor
      · intro hh
        cases hh with
        | refl => exact SameValue.refl
        | sequenceOf hs => exact SameValue.sequenceOf ((hi _ _).mp hs)
      · intro hh
        cases hh with
        | refl => exact SameValue.refl
        | sequenceOf hs => exact SameValue.sequenceOf ((hi _ _).mpr hs)
    | setOf s sz =>
      intro v w
      rw [closed_setOf]
      have hi := sameItems_iff (sub s (by simp only [Schema.setOf.sizeOf_spec]; omega))
      constructor
      · intro hh
        cases hh with
        | refl => exact SameValue.refl
        | setOf hs hp => exact SameValue.setOf ((hi _ _).mp hs) hp
      · intro hh
        cases hh with
        | refl => exact SameValue.refl
        | setOf hs hp => exact SameValue.setOf ((hi _ _).mpr hs) hp
    | choice alts =>
      intro v w
      rw [closed_choice]
      constructor
      · intro hh
        cases hh with
        | refl => exact SameValue.refl
        | choice hi hs =>
          rw [List.getElem?_map] at hi
          obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hi
          exact SameValue.choice ha
            ((sub a (sizeOf_alt_lt (List.mem_of_getElem? ha)) _ _).mp hs)
      · intro hh
        cases hh with
        | refl => exact SameValue.refl
        | choice hi hs =>
          refine SameValue.choice (by rw [List.getElem?_map, hi]; rfl) ?_
          exact (sub _ (sizeOf_alt_lt (List.mem_of_getElem? hi)) _ _).mpr hs
    | tagged t m s =>
      intro v w
      rw [closed_tagged]
      have hs := sub s (by simp only [Schema.tagged.sizeOf_spec]; omega)
      constructor
      · intro hh
        cases hh with
        | refl => exact SameValue.refl
        | tagged h => exact SameValue.tagged ((hs _ _).mp h)
      · intro hh
        cases hh with
        | refl => exact SameValue.refl
        | tagged h => exact SameValue.tagged ((hs _ _).mpr h)
    | boolean | integer | enumerated _ | bitString _ _ | octetString _ | null | oid | string _ _
    | utcTime | generalizedTime =>
      intro v w
      rw [closed_prim rfl]

theorem sameValue_closed (s : Schema) (v w : Value) : SameValue s.closed v w ↔ SameValue s v w :=
  sameValue_closed_aux _ s rfl v w

/-! ## Closing a schema keeps encodings -/

theorem encItems_closed {s : Schema} (h : ∀ v n, Enc s.closed v n → Enc s v n) :
    ∀ {vs : List Value} {ns : List Node}, EncItems s.closed vs ns → EncItems s vs ns
  | _, _, .nil => EncItems.nil
  | _, _, .cons he hl => EncItems.cons (h _ _ he) (encItems_closed h hl)

theorem encFields_closed : ∀ (fs : List (Schema × Presence)),
    (∀ f, f ∈ fs → ∀ v n, Enc f.1.closed v n → Enc f.1 v n) →
    ∀ (vs : List (Option Value)) (ns : List Node),
      EncFields (fs.map (fun f => (f.1.closed, f.2))) vs ns → EncFields fs vs ns
  | [], _, vs, ns, h => by
    simp only [List.map_nil] at h
    cases h; exact EncFields.nil
  | (s, p) :: fs, hP, vs, ns, h => by
    have ih := encFields_closed fs (fun f hf => hP f (by simp [hf]))
    have hs := hP (s, p) (by simp)
    simp only [List.map_cons] at h
    cases h with
    | present he hnd hl =>
      exact EncFields.present (hs _ _ he)
        (fun d hd hsv => hnd d hd ((sameValue_closed s _ _).mpr hsv)) (ih _ _ hl)
    | absent hl => exact EncFields.absent (ih _ _ hl)
    | defaultOmitted hsv he hl =>
      exact EncFields.defaultOmitted ((sameValue_closed s _ _).mp hsv) (hs _ _ he) (ih _ _ hl)

theorem enc_closed_aux : ∀ (k : Nat) (s : Schema), sizeOf s = k →
    ∀ v n, Enc s.closed v n → Enc s v n := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro s hk
    have sub : ∀ s', sizeOf s' < sizeOf s → ∀ v n, Enc s'.closed v n → Enc s' v n :=
      fun s' hs' => ih _ (by omega) s' rfl
    cases s with
    | openType s =>
      intro v n h
      rw [closed_openType] at h
      cases h with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | openType h' =>
        exact Enc.openType (sub s (by simp only [Schema.openType.sizeOf_spec]; omega) _ _ h')
    | sequence fs ext =>
      intro v n h
      rw [closed_sequence] at h
      cases h with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | sequence hf hx _ _ =>
        have hxs := hx rfl
        subst hxs
        refine Enc.sequence (encFields_closed fs (fun f hf =>
          sub f.1 (sizeOf_field_lt_sequence ext hf)) _ _ hf) (fun _ => rfl) (by simp) ?_
        intro x rest h; cases h
    | set fs =>
      intro v n h
      rw [closed_set] at h
      cases h with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | set hf hp hord =>
        exact Enc.set (encFields_closed fs (fun f hf => sub f.1 (sizeOf_field_lt_set hf)) _ _ hf) hp hord
    | sequenceOf s sz =>
      intro v n h
      rw [closed_sequenceOf] at h
      cases h with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | sequenceOf hi hsz =>
        exact Enc.sequenceOf (encItems_closed
          (sub s (by simp only [Schema.sequenceOf.sizeOf_spec]; omega)) hi) hsz
    | setOf s sz =>
      intro v n h
      rw [closed_setOf] at h
      cases h with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | setOf hi hsz hp hord =>
        exact Enc.setOf (encItems_closed
          (sub s (by simp only [Schema.setOf.sizeOf_spec]; omega)) hi) hsz hp hord
    | choice alts =>
      intro v n h
      rw [closed_choice] at h
      cases h with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | choice hi ha =>
        rw [List.getElem?_map] at hi
        obtain ⟨a, hai, rfl⟩ := Option.map_eq_some_iff.mp hi
        exact Enc.choice hai (sub a (sizeOf_alt_lt (List.mem_of_getElem? hai)) _ _ ha)
    | tagged t m s =>
      intro v n h
      rw [closed_tagged] at h
      have hs := sub s (by simp only [Schema.tagged.sizeOf_spec]; omega)
      cases h with
      | prim hk _ _ _ _ => simp [Schema.primKind] at hk
      | explicit h' => exact Enc.explicit (hs _ _ h')
      | implicit h' => exact Enc.implicit (hs _ _ h')
    | boolean | integer | enumerated _ | bitString _ _ | octetString _ | null | oid | string _ _
    | utcTime | generalizedTime =>
      intro v n h
      rwa [closed_prim rfl] at h

theorem enc_closed {s : Schema} {v : Value} {n : Node} (h : Enc s.closed v n) : Enc s v n :=
  enc_closed_aux _ s rfl v n h

/-! ## Round trip -/

/-- What a sender encodes is a valid encoding of the same value for the
receiver. -/
theorem encodes_decodes {s : Schema} {v : Value} {b : Bytes} (h : Encodes s v b) : Decodes s b v := by
  obtain ⟨n, he, hl, hb⟩ := h
  exact ⟨n, enc_closed he, hl, hb⟩

/-- A conforming decoder accepts exactly the valid encodings. -/
theorem decoderCorrect_accepts_iff {dec : Schema → Bytes → Except Error Value}
    (hd : DecoderCorrect dec) {s : Schema} (hs : WellFormed s) (b : Bytes) :
    (∃ v, dec s b = .ok v) ↔ Valid s b := by
  constructor
  · rintro ⟨v, hv⟩; exact ⟨v, (hd s hs b).1 v hv⟩
  · exact (hd s hs b).2.1

/-- What a conforming decoder answers is the one meaning of the input. -/
theorem decoderCorrect_value {dec : Schema → Bytes → Except Error Value}
    (hd : DecoderCorrect dec) {s : Schema} (hs : WellFormed s) {b : Bytes} {v w : Value}
    (hv : dec s b = .ok v) (hw : Decodes s b w) : SameValue s v w :=
  decodes_unique hs ((hd s hs b).1 v hv) hw

/-- Encoding then decoding gives back the value: whatever a conforming encoder
writes, every conforming decoder reads as the same abstract value. -/
theorem roundtrip {dec : Schema → Bytes → Except Error Value} {enc : Schema → Value → Option Bytes}
    (hd : DecoderCorrect dec) (he : EncoderCorrect enc) {s : Schema} (hs : WellFormed s)
    {v : Value} {b : Bytes} (h : enc s v = some b) : ∃ v', dec s b = .ok v' ∧ SameValue s v' v := by
  have hdec := encodes_decodes ((he s hs v).1 b h).2
  obtain ⟨v', hv'⟩ := (hd s hs b).2.1 ⟨v, hdec⟩
  exact ⟨v', hv', decoderCorrect_value hd hs hv' hdec⟩

end Asn1Spec

end
