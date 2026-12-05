import Http3.Witnesses.Core

set_option autoImplicit false

/-! # What the spec reads from a SETTINGS payload (RFC 9114 section 7.2.4)

Facts about `Http3Spec.settingsParams` alone, used to state what the reader
does: the parameters of a payload that starts with complete parameters `ps`
start with `ps` (`params_prefix`); a payload that ends inside a parameter is
not a sequence of complete ones (`params_cut_first`, `params_cut_second`);
a parameter whose identifier is whole is either read, with that identifier,
or the payload ends inside it (`params_after_id`). -/

open Http3Spec Http3Spec.Properties.Wire

namespace Http3Rfc.SettingsSpec

theorem aux_fuel : ∀ (n : Nat) (p : Bytes) (f1 f2 : Nat), p.length ≤ n → p.length ≤ f1 →
    p.length ≤ f2 → settingsParamsAux f1 p = settingsParamsAux f2 p := by
  intro n
  induction n with
  | zero =>
    intro p f1 f2 hn _ _
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    cases f1 <;> cases f2 <;> rfl
  | succ n ih =>
    intro p f1 f2 hn h1 h2
    cases p with
    | nil => cases f1 <;> cases f2 <;> rfl
    | cons x xs =>
      obtain ⟨g1, rfl⟩ : ∃ g, f1 = g + 1 := ⟨f1 - 1, by simp at h1; omega⟩
      obtain ⟨g2, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by simp at h2; omega⟩
      rw [settingsParamsAux_succ g1 _ (List.cons_ne_nil x xs),
        settingsParamsAux_succ g2 _ (List.cons_ne_nil x xs)]
      split
      · rfl
      · rename_i id r hr
        have hr1 := Wire.Varint.decode_shorter hr
        split
        · rfl
        · rename_i v r' hr'
          have hr2 := Wire.Varint.decode_shorter hr'
          simp only [List.length_cons] at hr1 hn h1 h2
          rw [ih r' g1 g2 (by omega) (by omega) (by omega)]

theorem params_prefix {ps : List Setting} {e : Bytes} (h : SettingsEncoding ps e) (m : Bytes) :
    settingsParams (e ++ m) = (ps ++ (settingsParams m).1, (settingsParams m).2) := by
  induction h with
  | nil => simp
  | @cons s ps a b rest ha hb _ ih =>
    have ne : a ++ b ++ rest ++ m ≠ [] := by
      intro e'; exact varint_ne_nil ha (List.append_eq_nil_iff.mp
        (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp e').1).1).1
    unfold settingsParams
    obtain ⟨g, hg⟩ : ∃ g, (a ++ b ++ rest ++ m).length = g + 1 :=
      ⟨(a ++ b ++ rest ++ m).length - 1, by
        have := List.length_pos_iff.mpr ne; omega⟩
    rw [hg, settingsParamsAux_succ g _ ne, List.append_assoc, List.append_assoc,
      decode_encoded ha (b ++ (rest ++ m))]
    simp only
    rw [decode_encoded hb (rest ++ m)]
    simp only
    have hlen : (rest ++ m).length ≤ g := by
      have := varint_ne_nil ha
      have : 1 ≤ a.length := List.length_pos_iff.mpr this
      simp only [List.length_append] at hg ⊢
      omega
    rw [aux_fuel _ (rest ++ m) g (rest ++ m).length (le_refl _) hlen (le_refl _)]
    have := ih
    unfold settingsParams at this
    rw [this]
    simp

theorem params_cut_first (r : Bytes) (hne : r ≠ []) (h : decodeVarint r = none) :
    settingsParams r = ([], false) := by
  unfold settingsParams
  obtain ⟨g, hg⟩ : ∃ g, r.length = g + 1 := ⟨r.length - 1, by
    have := List.length_pos_iff.mpr hne; omega⟩
  rw [hg, settingsParamsAux_succ g _ hne, h]

theorem params_cut_second (a r : Bytes) (id : Nat) (ha : decodeVarint a = some (id, []))
    (h : decodeVarint r = none) : settingsParams (a ++ r) = ([], false) := by
  have hne : a ++ r ≠ [] := by
    intro e
    have : a = [] := (List.append_eq_nil_iff.mp e).1
    subst this
    simp [decodeVarint, Wire.Varint.decode] at ha
  unfold settingsParams
  obtain ⟨g, hg⟩ : ∃ g, (a ++ r).length = g + 1 := ⟨(a ++ r).length - 1, by
    have := List.length_pos_iff.mpr hne; omega⟩
  have hd := Wire.Varint.decode_append ha r
  simp only [List.nil_append] at hd
  rw [hg, settingsParamsAux_succ g _ hne]
  simp only [decodeVarint] at h hd ⊢
  rw [hd]
  simp only [h]

theorem params_entry (a b m : Bytes) (id v : Nat) (ha : decodeVarint a = some (id, []))
    (hb : decodeVarint b = some (v, [])) :
    settingsParams (a ++ b ++ m) = (⟨id, v⟩ :: (settingsParams m).1, (settingsParams m).2) := by
  obtain ⟨ca, hca, enca⟩ := Wire.Varint.decode_encodes ha
  obtain ⟨cb, hcb, encb⟩ := Wire.Varint.decode_encodes hb
  simp only [List.append_nil] at hca hcb
  subst hca hcb
  have := params_prefix (SettingsEncoding.cons (s := ⟨id, v⟩) enca encb SettingsEncoding.nil) m
  simpa using this

theorem params_after_id (a m : Bytes) (id : Nat) (ha : decodeVarint a = some (id, [])) :
    (settingsParams (a ++ m)).2 = false ∨
      ∃ v rest, (settingsParams (a ++ m)).1 = ⟨id, v⟩ :: rest := by
  cases hm : decodeVarint m with
  | none => left; rw [params_cut_second a m id ha hm]
  | some p =>
    obtain ⟨v, r⟩ := p
    obtain ⟨cb, hcb, encb⟩ := Wire.Varint.decode_encodes hm
    subst hcb
    have hb : decodeVarint cb = some (v, []) := by
      have := decode_encoded encb []
      simpa using this
    right
    rw [← List.append_assoc, params_entry a cb r id v ha hb]
    exact ⟨v, _, rfl⟩

theorem encoding_snoc {ps : List Setting} {e : Bytes} (h : SettingsEncoding ps e) (a b : Bytes)
    (s : Setting) (ha : VarintEncoding s.id a) (hb : VarintEncoding s.value b) :
    SettingsEncoding (ps ++ [s]) (e ++ (a ++ b)) := by
  induction h with
  | nil => simpa using SettingsEncoding.cons ha hb SettingsEncoding.nil
  | @cons s' ps a' b' rest ha' hb' _ ih =>
    have := SettingsEncoding.cons ha' hb' ih
    simpa [List.append_assoc] using this

theorem hasDup_iff (l : List Nat) : hasDup l = true ↔ ¬ l.Nodup := by
  induction l with
  | nil => simp [hasDup]
  | cons x xs ih =>
    simp only [hasDup, Bool.or_eq_true, List.contains_iff_mem, ih, List.nodup_cons]
    tauto

/-- A SETTINGS payload the spec reads with an error required or permitted,
or that this reader refuses as more than it keeps (over 128 parameters) or
by RFC 9220 (`SETTINGS_ENABLE_CONNECT_PROTOCOL`, identifier 8, above 1). -/
def Bad (P : Bytes) : Prop :=
  (settingsParams P).2 = false ∨ (settingsParams P).1.any (fun s => isReservedH2Setting s.id) ∨
    hasDup ((settingsParams P).1.map (·.id)) = true ∨ 128 < (settingsParams P).1.length ∨
    ∃ st ∈ (settingsParams P).1, st.id = 8 ∧ 1 < st.value

end Http3Rfc.SettingsSpec
