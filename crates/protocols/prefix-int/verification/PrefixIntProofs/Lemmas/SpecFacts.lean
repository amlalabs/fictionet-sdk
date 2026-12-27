module

public import PrefixInt.Facts.ProtoSpec

/-! # Facts about the spec alone

Lemmas about the definitions in `spec/PrefixIntProtoSpec.lean` (RFC 7541 Section 5.1) that
the refinement proofs in `Refines/` use. This file imports the spec and
nothing from the translation, so it is checked once and never again when the
Rust changes.
-/

open PrefixInt

@[expose] public section

namespace PrefixIntFacts

/-! ## Facts about the spec's octet lists -/

theorem isContList_cons {a : UInt8} {m : List UInt8} (h : m ≠ []) :
    isContList (a :: m) = (contFlag a && isContList m) := by
  cases m with
  | nil => exact absurd rfl h
  | cons d r => rfl

theorem isContList_snoc (l : List UInt8) (c : UInt8) :
    isContList (l ++ [c]) = true ↔ (∀ x ∈ l, contFlag x = true) ∧ contFlag c = false := by
  induction l with
  | nil => simp [isContList]
  | cons a l ih =>
    rw [List.cons_append, isContList_cons (by simp), Bool.and_eq_true, ih]
    simp [and_assoc]

theorem isContList_split {es : List UInt8} (h : isContList es = true) :
    ∃ l c, es = l ++ [c] ∧ (∀ x ∈ l, contFlag x = true) ∧ contFlag c = false := by
  rcases List.eq_nil_or_concat es with rfl | ⟨l, c, rfl⟩
  · simp [isContList] at h
  · rw [List.concat_eq_append] at h ⊢
    exact ⟨l, c, rfl, (isContList_snoc l c).mp h⟩

theorem contValue_append (l m : List UInt8) :
    contValue (l ++ m) = contValue l + 128 ^ l.length * contValue m := by
  induction l with
  | nil => simp [contValue]
  | cons a l ih =>
    simp only [List.cons_append, contValue, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 128 (128 ^ l.length)]
    omega

theorem contValue_le_append (l m : List UInt8) : contValue l ≤ contValue (l ++ m) := by
  rw [contValue_append]; omega

/-- A continuation list that is a prefix of `cs ++ t`, where every octet of
`cs` has its flag set and `t` has at most one octet, is all of `cs ++ t`. -/
theorem contList_no_strict (es u cs t : List UInt8) (h : isContList es = true)
    (he : es ++ u = cs ++ t) (hcs : ∀ x ∈ cs, contFlag x = true) (ht : t.length ≤ 1) :
    u = [] := by
  induction es generalizing cs with
  | nil => simp [isContList] at h
  | cons a es ih =>
    cases es with
    | nil =>
      have ha : contFlag a = false := by simpa [isContList] using h
      cases cs with
      | nil =>
        simp only [List.cons_append, List.nil_append] at he
        rw [← he] at ht
        simp only [List.length_cons] at ht
        exact List.eq_nil_of_length_eq_zero (by omega)
      | cons c cs =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        have := hcs c (by simp)
        rw [← he.1, ha] at this
        exact absurd this (by simp)
    | cons d r =>
      rw [isContList_cons (by simp), Bool.and_eq_true] at h
      cases cs with
      | nil =>
        simp only [List.cons_append, List.nil_append] at he
        rw [← he] at ht
        simp at ht
      | cons c cs =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact ih cs h.2 (by simpa using he.2) (fun x hx => hcs x (by simp [hx]))

/-- Two octet lists either of which is a prefix of the other. -/
def Compat (a b : List UInt8) : Prop := a <+: b ∨ b <+: a

theorem compat_head {a b : UInt8} {x y : List UInt8} (h : Compat (a :: x) (b :: y)) :
    a = b := by
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
  · simp only [List.cons_append, List.cons.injEq] at hu; exact hu.1
  · simp only [List.cons_append, List.cons.injEq] at hu; exact hu.1.symm

/-- A representation that agrees with `b :: (cs ++ t)` as far as either
goes, where `b` has an all-ones prefix, every octet of `cs` has its flag set
and `t` has at most one octet, extends it. -/
theorem compat_form {N : PrefixSize} {b : UInt8} {cs t rep : List UInt8} {v : Nat}
    (hb : prefixBits N b = N.maxPrefix) (hcs : ∀ x ∈ cs, contFlag x = true)
    (ht : t.length ≤ 1) (hr : Represents N rep v) (hc : Compat rep (b :: (cs ++ t))) :
    ∃ ext, rep = b :: (cs ++ t ++ ext) ∧ v = N.maxPrefix + contValue (cs ++ t ++ ext) ∧
      isContList (cs ++ t ++ ext) = true := by
  cases hr with
  | inPrefix b' h =>
    have : b' = b := compat_head hc
    subst this; omega
  | extended b' es h hes =>
    have : b' = b := compat_head hc
    subst this
    rcases hc with ⟨u, hu⟩ | ⟨u, hu⟩
    · simp only [List.cons_append, List.cons.injEq] at hu
      have hu0 := contList_no_strict es u cs t hes hu.2 hcs ht
      subst hu0
      simp only [List.append_nil] at hu
      rw [← hu.2]
      exact ⟨[], by simp, by simp, by simpa using hes⟩
    · simp only [List.cons_append, List.cons.injEq] at hu
      rw [← hu.2]
      exact ⟨u, rfl, rfl, by rw [hu.2]; exact hes⟩

theorem rep_ne_nil {N : PrefixSize} {rep : List UInt8} {v : Nat} (h : Represents N rep v) :
    rep ≠ [] := by
  cases h <;> simp


/-! ## What a decided or undecided prefix of the input means -/

/-- Every representation that agrees with `done` as far as either goes is
over a limit: whatever octets follow `done`, the decoder rule requires the
decoding error. -/
def Doomed (N : PrefixSize) (L : Limits) (done : List UInt8) : Prop :=
  ∀ rep v, Represents N rep v → Compat rep done → ¬ Within L rep v

theorem doomed_empty (N : PrefixSize) (L : Limits) (h : L.maxOctets = 0) : Doomed N L [] := by
  intro rep v hr _ hw
  have := hw.2
  rw [h] at this
  exact rep_ne_nil hr (List.eq_nil_of_length_eq_zero (by omega))

theorem doomed_first_value {N : PrefixSize} {L : Limits} {b : UInt8}
    (hb : L.maxValue < prefixBits N b) : Doomed N L [b] := by
  intro rep v hr hc hw
  have hv := hw.1
  cases hr with
  | inPrefix b' h =>
    have : b' = b := compat_head (x := []) hc
    subst this; omega
  | extended b' cs h _ =>
    have : b' = b := compat_head hc
    subst this; omega

theorem doomed_first_len {N : PrefixSize} {L : Limits} {b : UInt8}
    (hb : prefixBits N b = N.maxPrefix) (hL : L.maxOctets < 2) : Doomed N L [b] := by
  intro rep v hr hc hw
  have hl := hw.2
  cases hr with
  | inPrefix b' h =>
    have : b' = b := compat_head (x := []) hc
    subst this; omega
  | extended b' cs h hcs =>
    have hne : cs ≠ [] := by rintro rfl; simp [isContList] at hcs
    have : cs.length ≠ 0 := fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
    simp only [List.length_cons] at hl
    omega

theorem doomed_rest_value {N : PrefixSize} {L : Limits} {b c : UInt8} {cs : List UInt8}
    (hb : prefixBits N b = N.maxPrefix) (hcs : ∀ x ∈ cs, contFlag x = true)
    (hv : L.maxValue < N.maxPrefix + contValue (cs ++ [c])) :
    Doomed N L (b :: (cs ++ [c])) := by
  intro rep v hr hc hw
  obtain ⟨ext, _, hve, _⟩ := compat_form (t := [c]) hb hcs (by simp) hr hc
  have := contValue_le_append (cs ++ [c]) ext
  have := hw.1
  omega

theorem doomed_rest_len {N : PrefixSize} {L : Limits} {b c : UInt8} {cs : List UInt8}
    (hb : prefixBits N b = N.maxPrefix) (hcs : ∀ x ∈ cs, contFlag x = true)
    (hc : contFlag c = true) (hL : L.maxOctets ≤ cs.length + 2) :
    Doomed N L (b :: (cs ++ [c])) := by
  intro rep v hr hcm hw
  obtain ⟨ext, hre, _, hl⟩ := compat_form (t := [c]) hb hcs (by simp) hr hcm
  have hne : ext ≠ [] := by
    rintro rfl
    rw [List.append_nil, isContList_snoc] at hl
    rw [hc] at hl
    exact absurd hl.2 (by simp)
  have : ext.length ≠ 0 := fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
  have hw2 := hw.2
  rw [hre] at hw2
  simp only [List.length_cons, List.length_append] at hw2
  omega

/-- Named witness that a prefix of `input` represents a value under `N`. -/
structure HasRepParts (N : PrefixSize) (input : List UInt8) where
  rep : List UInt8
  val : Nat
  rest : List UInt8
  eq : input = rep ++ rest
  represents : Represents N rep val

theorem HasRep.parts {N : PrefixSize} {input : List UInt8} (h : HasRep N input) :
    Nonempty (HasRepParts N input) := by
  rcases h with ⟨rep, v, rest, htail⟩
  exact ⟨{ rep := rep, val := v, rest := rest, eq := htail.1, represents := htail.2 }⟩

theorem HasRep.ofParts {N : PrefixSize} {input : List UInt8} (p : HasRepParts N input) :
    HasRep N input := by
  exists p.rep, p.val, p.rest
  exact ⟨p.eq, p.represents⟩

theorem no_rep_nil (N : PrefixSize) : ¬ HasRep N [] := by
  intro h
  obtain ⟨p⟩ := HasRep.parts h
  exact rep_ne_nil p.represents (List.append_eq_nil_iff.mp p.eq.symm).1

theorem no_rep_rest {N : PrefixSize} {b : UInt8} {cs : List UInt8}
    (hb : prefixBits N b = N.maxPrefix) (hcs : ∀ x ∈ cs, contFlag x = true) :
    ¬ HasRep N (b :: cs) := by
  intro h
  obtain ⟨p⟩ := HasRep.parts h
  have hc : Compat p.rep (b :: (cs ++ [])) := Or.inl ⟨p.rest, by simpa using p.eq.symm⟩
  obtain ⟨ext, hre, _, hl⟩ := compat_form (t := []) hb hcs (by simp) p.represents hc
  have hlen := congrArg List.length p.eq
  rw [hre] at hlen
  simp only [List.length_cons, List.length_append, List.length_nil] at hlen
  have hext : ext = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hext
  simp only [List.append_nil] at hl
  rcases isContList_split hl with ⟨l, c, hsplit⟩
  have hcf := hsplit.2.2
  have := hcs c (by rw [hsplit.1]; simp)
  rw [hcf] at this
  exact absurd this (by simp)

theorem contValue_zero : contValue [0] = 0 := by decide

theorem open_rest {N : PrefixSize} {L : Limits} {b : UInt8} {cs : List UInt8}
    (hb : prefixBits N b = N.maxPrefix) (hcs : ∀ x ∈ cs, contFlag x = true)
    (hv : N.maxPrefix + contValue cs ≤ L.maxValue) (hl : cs.length + 2 ≤ L.maxOctets) :
    ∃ ext v, Represents N (b :: cs ++ ext) v ∧ Within L (b :: cs ++ ext) v := by
  have hr := Represents.extended (N := N) b (cs ++ [0]) hb
    ((isContList_snoc cs 0).mpr ⟨hcs, by decide⟩)
  rw [contValue_append, contValue_zero, Nat.mul_zero, Nat.add_zero] at hr
  have hw : Within L (b :: cs ++ [0]) (N.maxPrefix + contValue cs) :=
    ⟨hv, by simp only [List.cons_append, List.length_cons, List.length_append]; omega⟩
  exact ⟨[0], _, by simpa using hr, hw⟩

theorem open_nil {N : PrefixSize} {L : Limits} (h : 1 ≤ L.maxOctets) :
    ∃ ext v, Represents N ([] ++ ext) v ∧ Within L ([] ++ ext) v := by
  have hp : prefixBits N 0 = 0 := by simp [prefixBits]
  have h2 : 2 ^ 1 ≤ 2 ^ N.n := Nat.pow_le_pow_right (by decide) N.one_le
  have hr := Represents.inPrefix (N := N) 0 (by rw [hp]; unfold PrefixSize.maxPrefix; omega)
  rw [hp] at hr
  have hw : Within L ([] ++ [0]) 0 := ⟨Nat.zero_le _, by simpa using h⟩
  exact ⟨[0], 0, by simpa using hr, hw⟩

/-! ## From the reader's state to the decoder rule -/

theorem must_of_good {N : PrefixSize} {L : Limits} {used rest : List UInt8} {v : Nat}
    (hr : Represents N used v) (hw : Within L used v) :
    DecoderMust N L (used ++ rest) (.value v used.length) := by
  constructor
  · intro rep v' rest' he hr'
    obtain ⟨h1, h2⟩ := represents_prefix_unique N hr hr' he
    subst h1; subst h2
    exact ⟨fun _ => rfl, fun hn => absurd hw hn⟩
  · intro hn
    exact absurd (HasRep.ofParts { rep := used, val := v, rest := rest, eq := rfl, represents := hr }) hn

theorem must_of_doomed {N : PrefixSize} {L : Limits} {used rest : List UInt8}
    (hd : Doomed N L used) : DecoderMust N L (used ++ rest) .decodingError := by
  constructor
  · intro rep v rest' he hr
    have hc : Compat rep used :=
      List.prefix_or_prefix_of_prefix ⟨rest', he.symm⟩ (List.prefix_append used rest)
    exact ⟨fun hw => absurd hw (hd rep v hr hc), fun _ => rfl⟩
  · intro _
    refine ⟨fun ⟨ext, v, hr, hw⟩ => ?_, fun _ => rfl⟩
    exact absurd hw (hd _ v hr (Or.inr ⟨rest ++ ext, by simp⟩))

theorem must_of_open {N : PrefixSize} {L : Limits} {used : List UInt8}
    (hn : ¬ HasRep N used)
    (hx : ∃ ext v, Represents N (used ++ ext) v ∧ Within L (used ++ ext) v) :
    DecoderMust N L used .needMore := by
  constructor
  · intro rep v rest he hr
    exact absurd (HasRep.ofParts { rep := rep, val := v, rest := rest, eq := he, represents := hr }) hn
  · intro _
    refine ⟨fun _ => rfl, fun hall => ?_⟩
    obtain ⟨ext, v, hr, hw⟩ := hx
    exact absurd hw (hall ext v hr)

theorem contEncodeFuel_fuel : ∀ (f g i : Nat), i ≤ f → i ≤ g →
    contEncodeFuel f i = contEncodeFuel g i :=
  contEncodeFuel_congr

theorem contEncode_small {r : Nat} (h : r < 128) : contEncode r = [UInt8.ofNat r] :=
  contEncode_of_lt h

theorem contEncode_big {r : Nat} (h : 128 ≤ r) :
    contEncode r = UInt8.ofNat (r % 128 + 128) :: contEncode (r / 128) :=
  contEncode_of_ge h

theorem contEncode_ne_nil (r : Nat) : contEncode r ≠ [] := by
  by_cases h : r < 128
  · rw [contEncode_small h]; simp
  · rw [contEncode_big (by omega)]; simp

/-! ## Encoding lengths

The same facts as `PrefixInt.Properties` in the spec's package, which is not
a Lean module and so cannot be imported here. -/

theorem contEncode_length_mono' :
    ∀ (i j : Nat), i ≤ j → (contEncode i).length ≤ (contEncode j).length := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro j hij
    have hj : 1 ≤ (contEncode j).length := by
      cases h : contEncode j with
      | nil => exact absurd h (contEncode_ne_nil j)
      | cons _ _ => simp
    by_cases hi : i < 128
    · rw [contEncode_of_lt hi]; simpa using hj
    · rw [contEncode_of_ge (i := i) (by omega), contEncode_of_ge (i := j) (by omega),
        List.length_cons, List.length_cons]
      have := ih (i / 128) (by omega) (j / 128) (Nat.div_le_div_right hij)
      omega

theorem rfcEncode_length_flags' (N : PrefixSize) (f g v : Nat) :
    (rfcEncode N f v).length = (rfcEncode N g v).length := by
  unfold rfcEncode
  by_cases hv : v < N.maxPrefix <;> simp [hv]

theorem rfcEncode_length_mono' (N : PrefixSize) (f : Nat) {v w : Nat} (h : v ≤ w) :
    (rfcEncode N f v).length ≤ (rfcEncode N 0 w).length := by
  rw [rfcEncode_length_flags' N f 0 v]
  unfold rfcEncode
  by_cases hv : v < N.maxPrefix
  · simp only [hv, ite_true, List.length_singleton]
    split <;> simp
  · have hw : ¬ w < N.maxPrefix := by omega
    simp only [hv, hw, ite_false, List.length_cons]
    have := contEncode_length_mono' (v - N.maxPrefix) (w - N.maxPrefix) (by omega)
    omega

end PrefixIntFacts
