import Asn1.Spec.ProtoSpec
import Asn1.Spec.ProtoSpec.Tail2

section

set_option autoImplicit false

/-!
# The header reader and the header writer agree

`readTlv` accepts exactly the identifier and length octets that
`identifierOctets` and `lengthOctets` write (X.690 8.1.2, 8.1.3, 10.1):

* `readTlv_build`: the written header reads back, with the contents and the
  octets after them.
* `readTlv_sound`: whatever `readTlv` accepts is a written header, so the
  reader never accepts a header DER forbids.
-/

namespace Asn1Spec

/-! ## Digits -/

/-- The value of digits in base `B`, most significant first. -/
def digitsValue (B : Nat) (ds : List Nat) : Nat := ds.foldl (fun acc d => acc * B + d) 0

theorem digitsValue_append (B : Nat) (ds : List Nat) (d : Nat) :
    digitsValue B (ds ++ [d]) = digitsValue B ds * B + d := by
  simp [digitsValue, List.foldl_append]

theorem foldl_ge (B : Nat) (hB : 1 ≤ B) : ∀ (l : List Nat) (acc : Nat),
    acc ≤ l.foldl (fun acc d => acc * B + d) acc
  | [], _ => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    have := foldl_ge B hB xs (acc * B + x)
    have : acc ≤ acc * B := Nat.le_mul_of_pos_right acc hB
    omega

section Digits

variable (B : Nat) (f : Nat → List Nat)

/-- What `base128` and `base256` share: the digits of `n` in base `B`. -/
def IsDigitFn : Prop := ∀ n, f n = if n < B then [n] else f (n / B) ++ [n % B]

variable {B f}

theorem digitFn_lt (hB : 1 < B) (hf : IsDigitFn B f) (n : Nat) : ∀ d, d ∈ f n → d < B := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro d hd
    rw [hf] at hd
    split at hd
    · rename_i hlt0; simp at hd; subst hd; exact hlt0
    · simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | hd
      · exact ih (n / B) (Nat.div_lt_self (by omega) (by omega)) d hd
      · rw [hd]; exact Nat.mod_lt _ (by omega)

theorem digitFn_ne_nil (hf : IsDigitFn B f) (n : Nat) : f n ≠ [] := by
  rw [hf]; split <;> simp

theorem digitFn_head (hB : 1 < B) (hf : IsDigitFn B f) (n : Nat) (hn : 0 < n) :
    ∀ d, (f n).head? = some d → 0 < d := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro d hd
    rw [hf] at hd
    split at hd
    · simp at hd; omega
    · rename_i hge
      obtain ⟨x, xs, hx⟩ : ∃ x xs, f (n / B) = x :: xs := by
        cases h : f (n / B) with
        | nil => exact absurd h (digitFn_ne_nil hf _)
        | cons x xs => exact ⟨x, xs, rfl⟩
      have hpos : 0 < n / B := Nat.div_pos (by omega) (by omega)
      have := ih (n / B) (Nat.div_lt_self (by omega) hB) hpos d
      rw [hx] at this hd
      simp only [List.cons_append, List.head?_cons] at hd this
      exact this hd

theorem digitFn_value (hB : 1 < B) (hf : IsDigitFn B f) (n : Nat) : digitsValue B (f n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [hf]
    split
    · simp [digitsValue]
    · rename_i hge
      rw [digitsValue_append, ih (n / B) (Nat.div_lt_self (by omega) (by omega))]
      exact Nat.div_add_mod' n B

/-- Digits below `B` whose first digit is not zero are the digits of their
value. -/
theorem digitFn_of_value (hB : 1 < B) (hf : IsDigitFn B f) : ∀ (k : Nat) (ds : List Nat),
    ds.length = k → ds ≠ [] → (∀ d, d ∈ ds → d < B) →
    (∀ d, ds.head? = some d → 0 < d) → f (digitsValue B ds) = ds := by
  intro k
  induction k with
  | zero => intro ds hl hne; exact absurd (List.eq_nil_of_length_eq_zero hl) hne
  | succ k ih =>
    intro ds hl _ hlt hhead
    rcases List.eq_nil_or_concat ds with hnil | ⟨ds', d, hcat⟩
    · subst hnil; simp at hl
    · simp only [List.concat_eq_append] at hcat
      subst hcat
      have hd : d < B := hlt d (by simp)
      rcases List.eq_nil_or_concat ds' with hnil' | ⟨ds'', d', hcat'⟩
      · subst hnil'
        simp only [digitsValue, List.nil_append, List.foldl_cons, List.foldl_nil, Nat.zero_mul,
          Nat.zero_add]
        rw [hf]; simp [hd]
      · simp only [List.concat_eq_append] at hcat'
        subst hcat'
        have hlen : (ds'' ++ [d']).length = k := by simp at hl ⊢; omega
        have hne : ds'' ++ [d'] ≠ [] := by simp
        have hlt' : ∀ x, x ∈ ds'' ++ [d'] → x < B := fun x hx => hlt x (by simp only [List.mem_append, List.mem_singleton] at hx ⊢; exact Or.inl hx)
        have hhead' : ∀ x, (ds'' ++ [d']).head? = some x → 0 < x := by
          intro x hx
          apply hhead x
          cases ds'' with
          | nil => simp_all
          | cons a as => simp_all
        have ih' := ih (ds'' ++ [d']) hlen hne hlt' hhead'
        have hpos : 0 < digitsValue B (ds'' ++ [d']) := by
          cases ds'' with
          | nil => simp [digitsValue] at hhead' ⊢; exact hhead'
          | cons a as =>
            have ha : 0 < a := hhead' a (by simp)
            have := foldl_ge B (by omega) (as ++ [d']) (0 * B + a)
            simp only [digitsValue, List.cons_append, List.foldl_cons]
            omega
        rw [digitsValue_append, hf]
        have hge : ¬ (digitsValue B (ds'' ++ [d']) * B + d < B) := by
          have : B ≤ digitsValue B (ds'' ++ [d']) * B := Nat.le_mul_of_pos_left B hpos
          omega
        simp only [hge, ↓reduceIte]
        have h1 : (digitsValue B (ds'' ++ [d']) * B + d) / B = digitsValue B (ds'' ++ [d']) := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd]; simp
        have h2 : (digitsValue B (ds'' ++ [d']) * B + d) % B = d := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
        rw [h1, h2, ih']

end Digits

theorem base128_digitFn : IsDigitFn 128 base128 := fun n => by rw [base128]
theorem base256_digitFn : IsDigitFn 256 base256 := fun n => by rw [base256]

theorem base128_lt (n : Nat) : ∀ d, d ∈ base128 n → d < 128 :=
  digitFn_lt (by decide) base128_digitFn n
theorem base128_ne_nil (n : Nat) : base128 n ≠ [] := digitFn_ne_nil base128_digitFn n
theorem base128_head (n : Nat) (hn : 0 < n) : ∀ d, (base128 n).head? = some d → 0 < d :=
  digitFn_head (by omega) base128_digitFn n hn
theorem digitsValue_base128 (n : Nat) : digitsValue 128 (base128 n) = n :=
  digitFn_value (by decide) base128_digitFn n
theorem base256_lt (n : Nat) : ∀ d, d ∈ base256 n → d < 256 :=
  digitFn_lt (by decide) base256_digitFn n
theorem base256_ne_nil (n : Nat) : base256 n ≠ [] := digitFn_ne_nil base256_digitFn n
theorem base256_head (n : Nat) (hn : 0 < n) : ∀ d, (base256 n).head? = some d → 0 < d :=
  digitFn_head (by omega) base256_digitFn n hn
theorem digitsValue_base256 (n : Nat) : digitsValue 256 (base256 n) = n :=
  digitFn_value (by decide) base256_digitFn n

theorem base128_digitsValue (ds : List Nat) (hne : ds ≠ []) (hlt : ∀ d, d ∈ ds → d < 128)
    (hhead : ∀ d, ds.head? = some d → 0 < d) : base128 (digitsValue 128 ds) = ds :=
  digitFn_of_value (by omega) base128_digitFn ds.length ds rfl hne hlt hhead

theorem base256_digitsValue (ds : List Nat) (hne : ds ≠ []) (hlt : ∀ d, d ∈ ds → d < 256)
    (hhead : ∀ d, ds.head? = some d → 0 < d) : base256 (digitsValue 256 ds) = ds :=
  digitFn_of_value (by omega) base256_digitFn ds.length ds rfl hne hlt hhead

theorem bigEndian_eq (c : Bytes) : bigEndian c = digitsValue 256 (c.map UInt8.toNat) := by
  simp only [bigEndian, digitsValue, List.foldl_map]

theorem base256_length_pos (n : Nat) : 1 ≤ (base256 n).length := by
  have := base256_ne_nil n
  cases h : base256 n with
  | nil => exact absurd h this
  | cons _ _ => simp

theorem base256_length_one (n : Nat) (h : n < 256) : base256 n = [n] := by
  rw [base256]; simp [h]

/-! ## Octets -/

theorem uint8_ofNat_toNat_of_lt (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

theorem uint8_eq_ofNat (b : UInt8) : UInt8.ofNat b.toNat = b := by
  simp

theorem uint8_toNat_lt (b : UInt8) : b.toNat < 256 := b.toNat_lt

/-! ## Identifier octets -/

theorem tagClass_ofBits_bits (c : TagClass) : TagClass.ofBits c.bits = c := by
  cases c <;> rfl

theorem tagClass_bits_lt (c : TagClass) : c.bits < 4 := by
  cases c <;> simp [TagClass.bits]

theorem tagClass_bits_ofBits (n : Nat) (h : n < 4) : (TagClass.ofBits n).bits = n := by
  simp only [TagClass.ofBits]
  have : n % 4 = n := Nat.mod_eq_of_lt h
  rw [this]
  match n, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem markContinuation_cons_cons (d e : Nat) (ds : List Nat) :
    markContinuation (d :: e :: ds) = UInt8.ofNat (d + 128) :: markContinuation (e :: ds) := rfl

/-- Reading the subsequent identifier octets the writer emits. -/
theorem readTagNumber_mark : ∀ (ds : List Nat) (acc : Nat) (rest : Bytes), ds ≠ [] →
    (∀ d, d ∈ ds → d < 128) →
    readTagNumber (markContinuation ds ++ rest) acc = .ok (ds.foldl (fun a d => a * 128 + d) acc, rest)
  | [], _, _, h, _ => absurd rfl h
  | [d], acc, rest, _, hlt => by
    have hd := hlt d (by simp)
    simp only [markContinuation, List.cons_append, List.nil_append, readTagNumber,
      List.foldl_cons, List.foldl_nil]
    rw [uint8_ofNat_toNat_of_lt d (by omega)]
    have : ¬ d ≥ 128 := by omega
    simp [this, Nat.mod_eq_of_lt hd]
  | d :: e :: ds, acc, rest, _, hlt => by
    have hd := hlt d (by simp)
    rw [markContinuation_cons_cons]
    simp only [List.cons_append, readTagNumber]
    rw [uint8_ofNat_toNat_of_lt (d + 128) (by omega)]
    have h1 : d + 128 ≥ 128 := by omega
    have h2 : (d + 128) % 128 = d := by omega
    simp only [h1, ↓reduceIte, h2]
    have := readTagNumber_mark (e :: ds) (acc * 128 + d) rest (by simp)
      (fun x hx => hlt x (by simp_all))
    rw [this]; simp

theorem readIdentifier_build (t : Tag) (k : Bool) (rest : Bytes) :
    readIdentifier (identifierOctets t k ++ rest) = .ok (t, k, rest) := by
  have hb := tagClass_bits_lt t.cls
  unfold identifierOctets
  by_cases hn : t.number ≤ 30
  · simp only [hn, ↓reduceIte, List.cons_append, List.nil_append, readIdentifier]
    have hv : t.cls.bits * 64 + (if k then 32 else 0) + t.number < 256 := by
      split <;> omega
    rw [uint8_ofNat_toNat_of_lt _ hv]
    have e1 : (t.cls.bits * 64 + (if k then 32 else 0) + t.number) % 32 = t.number := by
      split <;> omega
    have e2 : (t.cls.bits * 64 + (if k then 32 else 0) + t.number) / 64 = t.cls.bits := by
      split <;> omega
    have e3 : ((t.cls.bits * 64 + (if k then 32 else 0) + t.number) / 32 % 2 == 1) = k := by
      cases k <;> simp <;> omega
    have e4 : t.number < 31 := by omega
    simp only [e1, e2, e3, e4, ↓reduceIte, tagClass_ofBits_bits]
  · simp only [hn, ↓reduceIte, List.cons_append, readIdentifier]
    have hv : t.cls.bits * 64 + (if k then 32 else 0) + 31 < 256 := by
      split <;> omega
    rw [uint8_ofNat_toNat_of_lt _ hv]
    have e1 : (t.cls.bits * 64 + (if k then 32 else 0) + 31) % 32 = 31 := by
      split <;> omega
    have e2 : (t.cls.bits * 64 + (if k then 32 else 0) + 31) / 64 = t.cls.bits := by
      split <;> omega
    have e3 : ((t.cls.bits * 64 + (if k then 32 else 0) + 31) / 32 % 2 == 1) = k := by
      cases k <;> simp <;> omega
    simp only [e1, e2, e3, tagClass_ofBits_bits, show ¬ (31 < 31) from by omega, ↓reduceIte]
    have hne := base128_ne_nil t.number
    have hlt := base128_lt t.number
    have hhead := base128_head t.number (by omega)
    obtain ⟨d, ds, hds⟩ : ∃ d ds, base128 t.number = d :: ds := by
      cases h : base128 t.number with
      | nil => exact absurd h hne
      | cons d ds => exact ⟨d, ds, rfl⟩
    have hd0 : 0 < d := hhead d (by rw [hds]; rfl)
    have hd : d < 128 := hlt d (by rw [hds]; simp)
    -- the first subsequent octet
    have hfirst : ∃ s r', markContinuation (base128 t.number) ++ rest = s :: r' ∧ s.toNat % 128 ≠ 0 := by
      rw [hds]
      cases ds with
      | nil =>
        refine ⟨UInt8.ofNat d, rest, rfl, ?_⟩
        rw [uint8_ofNat_toNat_of_lt d (by omega)]; omega
      | cons e es =>
        refine ⟨UInt8.ofNat (d + 128), markContinuation (e :: es) ++ rest, rfl, ?_⟩
        rw [uint8_ofNat_toNat_of_lt (d + 128) (by omega)]; omega
    obtain ⟨s, r', hsr, hs⟩ := hfirst
    rw [hsr]
    simp only [hs, ↓reduceIte]
    rw [← hsr, readTagNumber_mark _ 0 rest hne hlt]
    have hval : (base128 t.number).foldl (fun a d => a * 128 + d) 0 = t.number :=
      digitsValue_base128 t.number
    simp only [hval, hn, ↓reduceIte]

/-! ## Length octets -/

theorem readLength_build (n : Nat) (h : LengthEncodable n) (rest : Bytes) :
    readLength (lengthOctets n ++ rest) = .ok (n, rest) := by
  unfold lengthOctets
  by_cases hs : n ≤ 127
  · simp only [hs, ↓reduceIte, List.cons_append, List.nil_append, readLength]
    rw [uint8_ofNat_toNat_of_lt n (by omega)]
    simp [show n < 128 from by omega]
  · simp only [hs, ↓reduceIte, List.cons_append, readLength]
    have hL : (base256 n).length ≤ 126 := h
    have hL1 := base256_length_pos n
    rw [uint8_ofNat_toNat_of_lt _ (by omega)]
    have a1 : ¬ (128 + (base256 n).length < 128) := by omega
    have a2 : ¬ (128 + (base256 n).length = 128) := by omega
    have a3 : ¬ (128 + (base256 n).length = 255) := by omega
    have a4 : 128 + (base256 n).length - 128 = (base256 n).length := by omega
    simp only [a1, a2, a3, a4, ↓reduceIte]
    have hmap : (List.map UInt8.ofNat (base256 n)).map UInt8.toNat = base256 n := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id (base256 n)]
      apply List.map_congr_left
      intro d hd
      exact uint8_ofNat_toNat_of_lt d (base256_lt n d hd)
    have htake : List.take (base256 n).length (List.map UInt8.ofNat (base256 n) ++ rest) =
        List.map UInt8.ofNat (base256 n) := by
      exact List.take_left' (by simp)
    have hdrop : List.drop (base256 n).length (List.map UInt8.ofNat (base256 n) ++ rest) = rest := by
      exact List.drop_left' (by simp)
    rw [htake, hdrop]
    have hlen : ¬ ((List.map UInt8.ofNat (base256 n)).length < (base256 n).length) := by simp
    simp only [hlen, ↓reduceIte]
    have hbig : bigEndian (List.map UInt8.ofNat (base256 n)) = n := by
      rw [bigEndian_eq, hmap, digitsValue_base256]
    have hhead : ¬ ((List.map UInt8.ofNat (base256 n)).head?.map UInt8.toNat = some 0) := by
      intro h0
      obtain ⟨d, ds, hds⟩ : ∃ d ds, base256 n = d :: ds := by
        cases h : base256 n with
        | nil => exact absurd h (base256_ne_nil n)
        | cons d ds => exact ⟨d, ds, rfl⟩
      have hd0 := base256_head n (by omega) d (by rw [hds]; rfl)
      have hd := base256_lt n d (by rw [hds]; simp)
      rw [hds] at h0
      simp only [List.map_cons, List.head?_cons, Option.map_some] at h0
      rw [uint8_ofNat_toNat_of_lt d hd] at h0
      simp at h0; omega
    simp only [hbig, hhead, false_or, show ¬ n < 128 from by omega, ↓reduceIte]

/-! ## One TLV -/

theorem readTlv_build (t : Tag) (k : Bool) (c r : Bytes) (h : LengthEncodable c.length) :
    readTlv (identifierOctets t k ++ lengthOctets c.length ++ c ++ r) =
      .ok (⟨t, k, c.length⟩, c, r) := by
  unfold readTlv
  rw [List.append_assoc, List.append_assoc, readIdentifier_build]
  simp only
  rw [readLength_build _ h]
  simp

/-! ## The reader accepts only what the writer writes -/

theorem readTagNumber_sound : ∀ (rest : Bytes) (acc n : Nat) (r : Bytes),
    readTagNumber rest acc = .ok (n, r) →
    ∃ init last, rest = init ++ [last] ++ r ∧ (∀ x, x ∈ init → 128 ≤ x.toNat) ∧
      last.toNat < 128 ∧ n = (init ++ [last]).foldl (fun a b => a * 128 + b.toNat % 128) acc
  | [], _, _, _, h => by
    rw [readTagNumber] at h; cases h
  | b :: rest, acc, n, r, h => by
    rw [readTagNumber] at h
    by_cases hb : b.toNat ≥ 128
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨init, last, h1, h2, h3, h4⟩ := readTagNumber_sound rest _ n r h
      refine ⟨b :: init, last, by simp [h1], ?_, h3, by simp [h4]⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hb
      · exact h2 x hx
    · simp only [hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], b, by simp, by simp, by omega, by simp⟩

theorem markContinuation_group : ∀ (init : Bytes) (last : UInt8), (∀ x, x ∈ init → 128 ≤ x.toNat) →
    last.toNat < 128 →
    markContinuation ((init ++ [last]).map (fun b => b.toNat % 128)) = init ++ [last]
  | [], last, _, hl => by
    simp only [List.nil_append, List.map_cons, List.map_nil, markContinuation,
      Nat.mod_eq_of_lt hl, uint8_eq_ofNat]
  | x :: init, last, hx, hl => by
    have hx0 := hx x (by simp)
    have hxl := uint8_toNat_lt x
    obtain ⟨e, es, hes⟩ : ∃ e es, (init ++ [last]).map (fun b => b.toNat % 128) = e :: es := by
      cases h : (init ++ [last]).map (fun b => b.toNat % 128) with
      | nil => simp at h
      | cons e es => exact ⟨e, es, rfl⟩
    have hrest := markContinuation_group init last (fun y hy => hx y (by simp [hy])) hl
    rw [hes] at hrest
    simp only [List.cons_append, List.map_cons]
    rw [hes, markContinuation_cons_cons, hrest]
    have : x.toNat % 128 + 128 = x.toNat := by omega
    rw [this, uint8_eq_ofNat]

theorem foldl_mod128 (g : Bytes) (acc : Nat) :
    g.foldl (fun a b => a * 128 + b.toNat % 128) acc =
      (g.map (fun b => b.toNat % 128)).foldl (fun a d => a * 128 + d) acc := by
  rw [List.foldl_map]

theorem identifier_byte (x : UInt8) (k : Nat) (hk : k ≤ 31) (hx : x.toNat % 32 = k) :
    UInt8.ofNat ((TagClass.ofBits (x.toNat / 64)).bits * 64 +
      (if (x.toNat / 32 % 2 == 1) = true then 32 else 0) + k) = x := by
  have hxl := uint8_toNat_lt x
  rw [tagClass_bits_ofBits _ (by omega)]
  have : x.toNat / 64 * 64 + (if (x.toNat / 32 % 2 == 1) = true then 32 else 0) + k = x.toNat := by
    by_cases hb : x.toNat / 32 % 2 = 1
    · simp [hb]; omega
    · simp [hb]; omega
  rw [this, uint8_eq_ofNat]

theorem readIdentifier_sound (b : Bytes) (t : Tag) (k : Bool) (r : Bytes)
    (h : readIdentifier b = .ok (t, k, r)) : b = identifierOctets t k ++ r := by
  cases b with
  | nil => simp [readIdentifier] at h
  | cons x rest =>
    simp only [readIdentifier] at h
    by_cases hlow : x.toNat % 32 < 31
    · simp only [hlow, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      unfold identifierOctets
      have hn : x.toNat % 32 ≤ 30 := by omega
      simp only [hn, ↓reduceIte, List.cons_append, List.nil_append]
      rw [identifier_byte x _ (by omega) rfl]
    · simp only [hlow, ↓reduceIte] at h
      cases rest with
      | nil => cases h
      | cons s tl =>
        simp only at h
        by_cases hs : s.toNat % 128 = 0
        · simp only [hs, ↓reduceIte] at h; cases h
        · simp only [hs, ↓reduceIte] at h
          rcases htag : readTagNumber (s :: tl) 0 with e | ⟨n, r'⟩
          · rw [htag] at h; cases h
          · rw [htag] at h
            simp only at h
            by_cases hn : n ≤ 30
            · simp only [hn, ↓reduceIte] at h; cases h
            · simp only [hn, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨init, last, h1, h2, h3, h4⟩ := readTagNumber_sound _ 0 n r' htag
              unfold identifierOctets
              simp only [hn, ↓reduceIte, List.cons_append]
              rw [identifier_byte x 31 (by omega) (by omega)]
              congr 1
              -- the subsequent octets are the minimal base-128 digits of `n`
              have hgroup := markContinuation_group init last h2 h3
              have hdig : base128 n = (init ++ [last]).map (fun b => b.toNat % 128) := by
                rw [h4, foldl_mod128]
                apply base128_digitsValue
                · simp
                · intro d hd
                  simp only [List.mem_map] at hd
                  obtain ⟨y, _, rfl⟩ := hd
                  omega
                · intro d hd
                  have hfirst : (init ++ [last]).head? = some s := by
                    cases init with
                    | nil =>
                      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1
                      simp [h1.1]
                    | cons i is =>
                      simp only [List.cons_append, List.cons.injEq] at h1
                      simp [h1.1]
                  rw [List.head?_map, hfirst] at hd
                  simp only [Option.map_some, Option.some.injEq] at hd
                  omega
              rw [hdig, hgroup, h1]

theorem readLength_sound (b : Bytes) (n : Nat) (r : Bytes)
    (h : readLength b = .ok (n, r)) : b = lengthOctets n ++ r ∧ LengthEncodable n := by
  cases b with
  | nil => simp [readLength] at h
  | cons x rest =>
    have hx := uint8_toNat_lt x
    simp only [readLength] at h
    by_cases hs : x.toNat < 128
    · simp only [hs, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, ?_⟩
      · unfold lengthOctets
        simp [show x.toNat ≤ 127 from by omega]
      · unfold LengthEncodable
        rw [base256_length_one _ (by omega)]; simp
    · have h128 : ¬ x.toNat = 128 := by
        intro he; simp [he] at h
      have h255 : ¬ x.toNat = 255 := by
        intro he; simp [he] at h
      simp only [hs, h128, h255, ↓reduceIte] at h
      generalize hds : List.take (x.toNat - 128) rest = ds at h
      by_cases htrunc : ds.length < x.toNat - 128
      · simp only [htrunc, ↓reduceIte] at h; cases h
      · simp only [htrunc, ↓reduceIte] at h
        by_cases hmin : (ds.head?.map UInt8.toNat) = some 0 ∨ bigEndian ds < 128
        · simp only [hmin, ↓reduceIte] at h; cases h
        · simp only [hmin, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hk : ds.length = x.toNat - 128 := by
            have := List.length_take_le (x.toNat - 128) rest
            rw [hds] at this
            omega
          have hnot0 : ∀ d, (ds.map UInt8.toNat).head? = some d → 0 < d := by
            intro d hd
            rw [List.head?_map] at hd
            have : ¬ (ds.head?.map UInt8.toNat = some 0) := fun h0 => hmin (Or.inl h0)
            rcases hh : ds.head? with _ | y
            · rw [hh] at hd; simp at hd
            · rw [hh] at hd this
              simp only [Option.map_some, Option.some.injEq] at hd this
              omega
          have hne : ds ≠ [] := by
            intro h0; rw [h0] at hk; simp at hk; omega
          have hdig : base256 (bigEndian ds) = ds.map UInt8.toNat := by
            rw [bigEndian_eq]
            apply base256_digitsValue
            · simpa using hne
            · intro d hd
              simp only [List.mem_map] at hd
              obtain ⟨y, _, rfl⟩ := hd
              exact uint8_toNat_lt y
            · exact hnot0
          have hge : 128 ≤ bigEndian ds := by
            have : ¬ bigEndian ds < 128 := fun h0 => hmin (Or.inr h0)
            omega
          refine ⟨?_, ?_⟩
          · unfold lengthOctets
            simp only [show ¬ bigEndian ds ≤ 127 from by omega, ↓reduceIte, hdig, List.length_map,
              hk, List.cons_append, List.cons.injEq]
            constructor
            · have : 128 + (x.toNat - 128) = x.toNat := by omega
              rw [this, uint8_eq_ofNat]
            · rw [List.map_map]
              have : (UInt8.ofNat ∘ UInt8.toNat) = id := by funext y; simp
              rw [this, List.map_id, ← hds, List.take_append_drop]
          · unfold LengthEncodable
            rw [hdig, List.length_map, hk]
            omega

theorem readTlv_sound (b : Bytes) (h : Header) (c r : Bytes) (hr : readTlv b = .ok (h, c, r)) :
    b = identifierOctets h.tag h.constructed ++ lengthOctets h.length ++ c ++ r ∧
      c.length = h.length ∧ LengthEncodable h.length := by
  unfold readTlv at hr
  rcases hid : readIdentifier b with e | ⟨t, k, r1⟩
  · rw [hid] at hr; cases hr
  · rw [hid] at hr
    simp only at hr
    rcases hlen : readLength r1 with e | ⟨len, r2⟩
    · rw [hlen] at hr; cases hr
    · rw [hlen] at hr
      simp only at hr
      by_cases htrunc : (List.take len r2).length < len
      · simp only [htrunc, ↓reduceIte] at hr; cases hr
      · simp only [htrunc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        have h1 := readIdentifier_sound _ _ _ _ hid
        obtain ⟨h2, h3⟩ := readLength_sound _ _ _ hlen
        have hc : (List.take len r2).length = len := by
          have := List.length_take_le len r2
          omega
        refine ⟨?_, hc, h3⟩
        simp only [h1, h2, List.append_assoc, List.take_append_drop]

end Asn1Spec

end
