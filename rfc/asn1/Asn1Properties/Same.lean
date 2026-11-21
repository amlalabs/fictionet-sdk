import Asn1Properties.Satisfiable

set_option autoImplicit false

/-!
# `SameValue` is an equivalence

X.690 11.5 compares a component with its DEFAULT value as abstract values,
and `SameValue` says when two `Value` terms are one abstract value. It is
reflexive by its first rule; here it is shown symmetric and transitive
(`SameValue.symm`, `SameValue.trans`), so it is an equivalence on the values
of every schema (`sameValue_equivalence`).
-/

namespace Asn1Spec

/-! ## Sizes of component schemas -/

theorem sizeOf_field_lt_sequence {f : Schema × Presence} {fs : List (Schema × Presence)} (ext : Bool)
    (h : f ∈ fs) : sizeOf f.1 < sizeOf (Schema.sequence fs ext) := by
  have := List.sizeOf_lt_of_mem h
  obtain ⟨s, p⟩ := f
  simp only [Schema.sequence.sizeOf_spec, Prod.mk.sizeOf_spec] at this ⊢
  omega

theorem sizeOf_field_lt_set {f : Schema × Presence} {fs : List (Schema × Presence)}
    (h : f ∈ fs) : sizeOf f.1 < sizeOf (Schema.set fs) := by
  have := List.sizeOf_lt_of_mem h
  obtain ⟨s, p⟩ := f
  simp only [Schema.set.sizeOf_spec, Prod.mk.sizeOf_spec] at this ⊢
  omega

theorem sizeOf_alt_lt {a : Schema} {alts : List Schema} (h : a ∈ alts) :
    sizeOf a < sizeOf (Schema.choice alts) := by
  have := List.sizeOf_lt_of_mem h
  simp only [Schema.choice.sizeOf_spec]
  omega

/-! ## Lists of items -/

/-- Item-by-item sameness commutes with reordering. -/
theorem perm_sameItems {s : Schema} {us ws : List Value} (hp : us.Perm ws) :
    ∀ xs, SameItems s ws xs → ∃ ys, SameItems s us ys ∧ ys.Perm xs := by
  induction hp with
  | nil => intro xs h; cases h; exact ⟨[], SameItems.nil, List.Perm.nil⟩
  | cons x _ ih =>
    intro xs h
    cases h with
    | cons hv hs =>
      obtain ⟨ys, hy, hyp⟩ := ih _ hs
      exact ⟨_, SameItems.cons hv hy, List.Perm.cons _ hyp⟩
  | swap x y l =>
    intro xs h
    cases h with
    | cons hx h' =>
      cases h' with
      | cons hy hl =>
        exact ⟨_, SameItems.cons hy (SameItems.cons hx hl), List.Perm.swap _ _ _⟩
  | trans _ _ ih1 ih2 =>
    intro xs h
    obtain ⟨zs, hz, hzp⟩ := ih2 xs h
    obtain ⟨ys, hy, hyp⟩ := ih1 zs hz
    exact ⟨ys, hy, hyp.trans hzp⟩

theorem sameItems_refl (s : Schema) : ∀ (vs : List Value), SameItems s vs vs
  | [] => SameItems.nil
  | _ :: vs => SameItems.cons SameValue.refl (sameItems_refl s vs)

theorem sameFields_refl : ∀ (fs : List (Schema × Presence)) (vs : List (Option Value)),
    vs.length = fs.length → SameFields fs vs vs
  | [], [], _ => SameFields.nil
  | (_, _) :: fs, none :: vs, h => SameFields.none (sameFields_refl fs vs (by simpa using h))
  | (_, _) :: fs, some _ :: vs, h =>
    SameFields.some SameValue.refl (sameFields_refl fs vs (by simpa using h))

/-! ## Named bits -/

theorem namedBits_common {b1 b2 : List Bool} {j1 i2 : Nat}
    (h : b1 ++ List.replicate j1 false = b2 ++ List.replicate i2 false) :
    (∃ m, b2 = b1 ++ List.replicate m false) ∨ (∃ m, b1 = b2 ++ List.replicate m false) := by
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · left
    have := (List.append_eq_replicate_iff.mp h2.symm).2.1
    exact ⟨as.length, by rw [h1, ← this]⟩
  · right
    have := (List.append_eq_replicate_iff.mp h2.symm).2.1
    exact ⟨bs.length, by rw [h1, ← this]⟩

theorem sameValue_bitString_inv {nb : Bool} {sz : SizeRange} {u v : Value}
    (h : SameValue (.bitString nb sz) u v) :
    u = v ∨ (nb = true ∧ ∃ b i j, u = .bitString (b ++ List.replicate i false) ∧
      v = .bitString (b ++ List.replicate j false)) := by
  cases h with
  | refl => exact Or.inl rfl
  | namedBits => exact Or.inr ⟨rfl, _, _, _, rfl, rfl⟩

/-! ## Symmetry and transitivity -/

/-- Symmetry and transitivity of `SameValue` at schema `s`. -/
def SameEquiv (s : Schema) : Prop :=
  (∀ u v, SameValue s u v → SameValue s v u) ∧
    ∀ u v w, SameValue s u v → SameValue s v w → SameValue s u w

theorem sameItems_symm {s : Schema} (hs : SameEquiv s) :
    ∀ {us vs : List Value}, SameItems s us vs → SameItems s vs us
  | _, _, .nil => SameItems.nil
  | _, _, .cons hv hl => SameItems.cons (hs.1 _ _ hv) (sameItems_symm hs hl)

theorem sameItems_trans {s : Schema} (hs : SameEquiv s) :
    ∀ {us vs ws : List Value}, SameItems s us vs → SameItems s vs ws → SameItems s us ws
  | _, _, _, .nil, .nil => SameItems.nil
  | _, _, _, .cons hv hl, .cons hw hl' =>
    SameItems.cons (hs.2 _ _ _ hv hw) (sameItems_trans hs hl hl')

theorem sameFields_symm : ∀ {fs : List (Schema × Presence)}, (∀ f, f ∈ fs → SameEquiv f.1) →
    ∀ {vs ws : List (Option Value)}, SameFields fs vs ws → SameFields fs ws vs
  | _, _, _, _, .nil => SameFields.nil
  | _, h, _, _, .none hl => SameFields.none (sameFields_symm (fun f hf => h f (by simp [hf])) hl)
  | (s, p) :: _, h, _, _, .some hv hl =>
    SameFields.some ((h (s, p) (by simp)).1 _ _ hv)
      (sameFields_symm (fun f hf => h f (by simp [hf])) hl)

theorem sameFields_trans : ∀ {fs : List (Schema × Presence)}, (∀ f, f ∈ fs → SameEquiv f.1) →
    ∀ {us vs ws : List (Option Value)}, SameFields fs us vs → SameFields fs vs ws →
      SameFields fs us ws
  | _, _, _, _, _, .nil, .nil => SameFields.nil
  | _, h, _, _, _, .none hl, .none hl' =>
    SameFields.none (sameFields_trans (fun f hf => h f (by simp [hf])) hl hl')
  | (s, p) :: _, h, _, _, _, .some hv hl, .some hw hl' =>
    SameFields.some ((h (s, p) (by simp)).2 _ _ _ hv hw)
      (sameFields_trans (fun f hf => h f (by simp [hf])) hl hl')

theorem sameEquiv_all : ∀ (n : Nat) (s : Schema), sizeOf s = n → SameEquiv s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s hn
    have sub : ∀ s', sizeOf s' < sizeOf s → SameEquiv s' := fun s' h => ih _ (by omega) s' rfl
    cases s with
    | bitString nb sz =>
      refine ⟨?_, ?_⟩
      · intro u v h
        cases h with
        | refl => exact SameValue.refl
        | namedBits => exact SameValue.namedBits
      · intro u v w h1 h2
        rcases sameValue_bitString_inv h1 with rfl | ⟨rfl, b1, i1, j1, rfl, rfl⟩
        · exact h2
        rcases sameValue_bitString_inv h2 with h | ⟨_, b2, i2, j2, heq, rfl⟩
        · rw [← h]; exact SameValue.namedBits
        · simp only [Value.bitString.injEq] at heq
          rcases namedBits_common heq with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have : b1 ++ List.replicate m false ++ List.replicate j2 false =
                b1 ++ List.replicate (m + j2) false := by
              rw [List.append_assoc, List.replicate_append_replicate]
            rw [this]; exact SameValue.namedBits
          · have : b2 ++ List.replicate m false ++ List.replicate i1 false =
                b2 ++ List.replicate (m + i1) false := by
              rw [List.append_assoc, List.replicate_append_replicate]
            rw [this]; exact SameValue.namedBits
    | string k sz =>
      refine ⟨?_, ?_⟩
      · intro u v h
        cases h with
        | refl => exact SameValue.refl
        | teletex hs => exact SameValue.teletex (Charsets.Iso2022.sameString_equivalence.symm hs)
      · intro u v w h1 h2
        cases h1 with
        | refl => exact h2
        | teletex hs =>
          cases h2 with
          | refl => exact SameValue.teletex hs
          | teletex hs' => exact SameValue.teletex (Charsets.Iso2022.sameString_equivalence.trans hs hs')
    | sequence fs ext =>
      have hf : ∀ f, f ∈ fs → SameEquiv f.1 := fun f hf => sub _ (sizeOf_field_lt_sequence ext hf)
      refine ⟨?_, ?_⟩
      · intro u v h
        cases h with
        | refl => exact SameValue.refl
        | sequence hs => exact SameValue.sequence (sameFields_symm hf hs)
      · intro u v w h1 h2
        cases h1 with
        | refl => exact h2
        | sequence hs =>
          cases h2 with
          | refl => exact SameValue.sequence hs
          | sequence hs' => exact SameValue.sequence (sameFields_trans hf hs hs')
    | set fs =>
      have hf : ∀ f, f ∈ fs → SameEquiv f.1 := fun f hf => sub _ (sizeOf_field_lt_set hf)
      refine ⟨?_, ?_⟩
      · intro u v h
        cases h with
        | refl => exact SameValue.refl
        | set hs => exact SameValue.set (sameFields_symm hf hs)
      · intro u v w h1 h2
        cases h1 with
        | refl => exact h2
        | set hs =>
          cases h2 with
          | refl => exact SameValue.set hs
          | set hs' => exact SameValue.set (sameFields_trans hf hs hs')
    | sequenceOf s sz =>
      have he : SameEquiv s := sub s (by simp only [Schema.sequenceOf.sizeOf_spec]; omega)
      refine ⟨?_, ?_⟩
      · intro u v h
        cases h with
        | refl => exact SameValue.refl
        | sequenceOf hs => exact SameValue.sequenceOf (sameItems_symm he hs)
      · intro u v w h1 h2
        cases h1 with
        | refl => exact h2
        | sequenceOf hs =>
          cases h2 with
          | refl => exact SameValue.sequenceOf hs
          | sequenceOf hs' => exact SameValue.sequenceOf (sameItems_trans he hs hs')
    | setOf s sz =>
      have he : SameEquiv s := sub s (by simp only [Schema.setOf.sizeOf_spec]; omega)
      refine ⟨?_, ?_⟩
      · intro u v h
        cases h with
        | refl => exact SameValue.refl
        | setOf hs hp =>
          -- vs ≈ us ~ ws, so ws ~ us ≈ vs
          obtain ⟨ys, hy, hyp⟩ := perm_sameItems hp.symm _ (sameItems_symm he hs)
          exact SameValue.setOf hy hyp
      · intro u v w h1 h2
        cases h1 with
        | refl => exact h2
        | setOf hs hp =>
          cases h2 with
          | refl => exact SameValue.setOf hs hp
          | setOf hs' hp' =>
            obtain ⟨ys, hy, hyp⟩ := perm_sameItems hp _ hs'
            exact SameValue.setOf (sameItems_trans he hs hy) (hyp.trans hp')
    | choice alts =>
      refine ⟨?_, ?_⟩
      · intro u v h
        cases h with
        | refl => exact SameValue.refl
        | choice hi hs =>
          exact SameValue.choice hi ((sub _ (sizeOf_alt_lt (List.mem_of_getElem? hi))).1 _ _ hs)
      · intro u v w h1 h2
        cases h1 with
        | refl => exact h2
        | choice hi hs =>
          cases h2 with
          | refl => exact SameValue.choice hi hs
          | choice hi' hs' =>
            rw [hi] at hi'
            cases hi'
            exact SameValue.choice hi
              ((sub _ (sizeOf_alt_lt (List.mem_of_getElem? hi))).2 _ _ _ hs hs')
    | tagged t m s =>
      have he : SameEquiv s := sub s (by simp only [Schema.tagged.sizeOf_spec]; omega)
      refine ⟨?_, ?_⟩
      · intro u v h
        cases h with
        | refl => exact SameValue.refl
        | tagged hs => exact SameValue.tagged (he.1 _ _ hs)
      · intro u v w h1 h2
        cases h1 with
        | refl => exact h2
        | tagged hs =>
          cases h2 with
          | refl => exact SameValue.tagged hs
          | tagged hs' => exact SameValue.tagged (he.2 _ _ _ hs hs')
    | boolean | integer | enumerated _ | octetString _ | null | oid | utcTime | generalizedTime
    | openType _ =>
      refine ⟨?_, ?_⟩
      · intro u v h; cases h; exact SameValue.refl
      · intro u v w h1 h2; cases h1; exact h2

theorem SameValue.symm {s : Schema} {u v : Value} (h : SameValue s u v) : SameValue s v u :=
  (sameEquiv_all _ s rfl).1 u v h

theorem SameValue.trans {s : Schema} {u v w : Value} (h1 : SameValue s u v)
    (h2 : SameValue s v w) : SameValue s u w :=
  (sameEquiv_all _ s rfl).2 u v w h1 h2

/-- `SameValue s` is an equivalence on values, for every schema `s`. -/
theorem sameValue_equivalence (s : Schema) : Equivalence (SameValue s) :=
  ⟨fun _ => SameValue.refl, SameValue.symm, SameValue.trans⟩

end Asn1Spec
