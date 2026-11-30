module

public import PrefixInt.Spec.ProtoSpec

section

@[expose] public section

namespace PrefixInt
/-! ## Consistency of the rules

The decoder rule is only meaningful if an input can begin with at most one
representation: the representation is a prefix-free code. -/

theorem isContList_prefix_unique :
    ∀ (c₁ c₂ s₁ s₂ : List UInt8), isContList c₁ = true → isContList c₂ = true →
      c₁ ++ s₁ = c₂ ++ s₂ → c₁ = c₂
  | [], _, _, _, h, _, _ => by simp [isContList] at h
  | _ :: _, [], _, _, _, h, _ => by simp [isContList] at h
  | [a], [a'], _, _, _, _, he => by
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      rw [he.1]
  | [a], a' :: d' :: r', _, _, h₁, h₂, he => by
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      simp [isContList, he.1] at h₁ h₂
      exact absurd h₂.1 (by simpa using h₁)
  | a :: d :: r, [a'], _, _, h₁, h₂, he => by
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      simp [isContList, he.1] at h₁ h₂
      exact absurd h₁.1 (by simpa using h₂)
  | a :: d :: r, a' :: d' :: r', s₁, s₂, h₁, h₂, he => by
      simp only [List.cons_append, List.cons.injEq] at he
      simp only [isContList, Bool.and_eq_true] at h₁ h₂
      have ih := isContList_prefix_unique (d :: r) (d' :: r') s₁ s₂ h₁.2 h₂.2
        (by simpa using he.2)
      rw [he.1, ih]

theorem represents_prefix_unique (N : PrefixSize) {r₁ r₂ s₁ s₂ : List UInt8} {v₁ v₂ : Nat}
    (h₁ : Represents N r₁ v₁) (h₂ : Represents N r₂ v₂) (he : r₁ ++ s₁ = r₂ ++ s₂) :
    r₁ = r₂ ∧ v₁ = v₂ := by
  cases h₁ with
  | inPrefix b hb =>
    cases h₂ with
    | inPrefix b' hb' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨hb1, -⟩ := he; subst hb1; exact ⟨rfl, rfl⟩
    | extended b' cs' hb' _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨hb1, -⟩ := he; subst hb1; omega
  | extended b cs hb hc =>
    cases h₂ with
    | inPrefix b' hb' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨hb1, -⟩ := he; subst hb1; omega
    | extended b' cs' hb' hc' =>
      simp only [List.cons_append, List.cons.injEq] at he
      have := isContList_prefix_unique cs cs' s₁ s₂ hc hc' he.2
      obtain ⟨hb1, -⟩ := he; subst hb1; subst this; exact ⟨rfl, rfl⟩

/-- Every input has an outcome the decoder rule allows. -/
theorem decoderMust_satisfiable (N : PrefixSize) (L : Limits) (input : List UInt8) :
    ∃ o, DecoderMust N L input o := by
  classical
  by_cases h : HasRep N input
  · obtain ⟨rep, v, rest, he, hr⟩ := h
    refine ⟨if Within L rep v then .value v rep.length else .decodingError, ?_, ?_⟩
    · intro rep' v' rest' he' hr'
      obtain ⟨h1, h2⟩ := represents_prefix_unique N hr hr' (he.symm.trans he')
      subst h1; subst h2
      exact ⟨fun hw => by simp [hw], fun hw => by simp [hw]⟩
    · intro hn; exact absurd ⟨rep, v, rest, he, hr⟩ hn
  · by_cases hc : ∃ ext v, Represents N (input ++ ext) v ∧ Within L (input ++ ext) v
    · refine ⟨.needMore, ?_, fun _ => ⟨fun _ => rfl, fun hall => ?_⟩⟩
      · intro rep v rest he hr
        exact absurd ⟨rep, v, rest, he, hr⟩ h
      · obtain ⟨ext, v, hr, hw⟩ := hc
        exact absurd hw (hall ext v hr)
    · refine ⟨.decodingError, ?_, fun _ => ⟨fun hex => absurd hex hc, fun _ => rfl⟩⟩
      intro rep v rest he hr
      exact absurd ⟨rep, v, rest, he, hr⟩ h

/-! ## The RFC's encoder is an allowed encoder -/

theorem contEncodeFuel_props :
    ∀ (f i : Nat), i ≤ f →
      isContList (contEncodeFuel f i) = true ∧ contValue (contEncodeFuel f i) = i ∧
      (i ≠ 0 → (contEncodeFuel f i).getLast? ≠ some 0)
  | 0, i, h => by
      have : i = 0 := by omega
      subst this; simp [contEncodeFuel, isContList, contValue, contFlag, contBits]
  | f + 1, i, h => by
      by_cases hi : i < 128
      · have hm : i % 256 = i := Nat.mod_eq_of_lt (by omega)
        simp only [contEncodeFuel, hi, ite_true]
        refine ⟨?_, ?_, ?_⟩
        · simp [isContList, contFlag, UInt8.toNat_ofNat', hm, hi]
        · simp [contValue, contBits, UInt8.toNat_ofNat', hm, Nat.mod_eq_of_lt hi]
        · intro hz
          simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
          intro h0
          have := congrArg UInt8.toNat h0
          simp [UInt8.toNat_ofNat', hm] at this
          exact hz this
      · have ih := contEncodeFuel_props f (i / 128) (by omega)
        obtain ⟨ih1, ih2, ih3⟩ := ih
        have hm : (i % 128 + 128) % 256 = i % 128 + 128 := Nat.mod_eq_of_lt (by omega)
        simp only [contEncodeFuel, hi, ite_false]
        have hne : contEncodeFuel f (i / 128) ≠ [] := by
          intro hnil; rw [hnil] at ih1; simp [isContList] at ih1
        obtain ⟨d, r, hdr⟩ : ∃ d r, contEncodeFuel f (i / 128) = d :: r := by
          cases hc : contEncodeFuel f (i / 128) with
          | nil => exact absurd hc hne
          | cons d r => exact ⟨d, r, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hdr]; rw [hdr] at ih1
          simp [isContList, contFlag, UInt8.toNat_ofNat', hm, ih1]
        · simp only [contValue, contBits, UInt8.toNat_ofNat', hm, ih2]
          omega
        · intro _
          rw [hdr]; rw [hdr] at ih3
          simpa [List.getLast?_cons_cons] using ih3 (by omega)

theorem firstOctet_bits (N : PrefixSize) (flags p : Nat) (hf : FlagsFit N flags)
    (hp : p ≤ N.maxPrefix) :
    prefixBits N (UInt8.ofNat (flags * 2 ^ N.n + p)) = p ∧
    flagBits N (UInt8.ofNat (flags * 2 ^ N.n + p)) = flags := by
  obtain ⟨n, h1, h8⟩ := N
  unfold FlagsFit at hf
  unfold PrefixSize.maxPrefix at hp
  simp only [prefixBits, flagBits, UInt8.toNat_ofNat'] at hp hf ⊢
  have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hn with h | h | h | h | h | h | h | h <;> subst h <;> simp at hp hf ⊢ <;> omega

/-- The RFC's encoding pseudocode emits an allowed encoding, in minimal
form. -/
theorem rfcEncode_allowed (N : PrefixSize) (flags v : Nat) (hf : FlagsFit N flags) :
    EncoderMay N flags v (rfcEncode N flags v) ∧ IsMinimal (rfcEncode N flags v) := by
  unfold rfcEncode
  by_cases hv : v < N.maxPrefix
  · simp only [hv, ite_true]
    obtain ⟨hp, hfl⟩ := firstOctet_bits N flags v hf (by omega)
    refine ⟨⟨?_, _, _, rfl, hfl⟩, Or.inl (by simp)⟩
    have := Represents.inPrefix (N := N) (UInt8.ofNat (flags * 2 ^ N.n + v)) (by omega)
    rwa [hp] at this
  · simp only [hv, ite_false]
    obtain ⟨hp, hfl⟩ := firstOctet_bits N flags N.maxPrefix hf (Nat.le_refl _)
    obtain ⟨h1, h2, h3⟩ := contEncodeFuel_props (v - N.maxPrefix) (v - N.maxPrefix) (Nat.le_refl _)
    refine ⟨⟨?_, _, _, rfl, hfl⟩, ?_⟩
    · have := Represents.extended (N := N) (UInt8.ofNat (flags * 2 ^ N.n + N.maxPrefix))
        (contEncode (v - N.maxPrefix)) hp h1
      unfold contEncode at this
      rwa [h2, Nat.add_sub_cancel' (by omega)] at this
    · unfold IsMinimal contEncode
      by_cases hz : v - N.maxPrefix = 0
      · left
        rw [hz]; simp [contEncodeFuel]
      · right
        have hne : contEncodeFuel (v - N.maxPrefix) (v - N.maxPrefix) ≠ [] := by
          intro hnil; rw [hnil] at h1; simp [isContList] at h1
        obtain ⟨d, r, hdr⟩ : ∃ d r,
            contEncodeFuel (v - N.maxPrefix) (v - N.maxPrefix) = d :: r := by
          cases hc : contEncodeFuel (v - N.maxPrefix) (v - N.maxPrefix) with
          | nil => exact absurd hc hne
          | cons d r => exact ⟨d, r, rfl⟩
        have := h3 hz
        rw [hdr] at this ⊢
        simpa [List.getLast?_cons_cons] using this

theorem prefixBits_le (N : PrefixSize) (b : UInt8) : prefixBits N b ≤ N.maxPrefix := by
  have := Nat.mod_lt b.toNat (Nat.two_pow_pos N.n)
  unfold prefixBits PrefixSize.maxPrefix
  omega

theorem representsAt_iff (N : PrefixSize) (rep : List UInt8) (v : Nat) :
    RepresentsAt N.n rep v ↔ Represents N rep v :=
  ⟨fun ⟨_, r⟩ => r, fun r => ⟨⟨N.one_le, N.le_eight⟩, r⟩⟩

theorem encoderMayAt_iff (N : PrefixSize) (flags v : Nat) (out : List UInt8) :
    EncoderMayAt N.n flags v out ↔ EncoderMay N flags v out :=
  ⟨fun ⟨_, r⟩ => r, fun r => ⟨⟨N.one_le, N.le_eight⟩, r⟩⟩

/-- RFC 7541 Section 5.1, written out for a numbered prefix size: the first
octet keeps `flags` above the prefix; a value below `2^n - 1` is the prefix
alone; otherwise the prefix is all ones and continuation octets carry the
rest. -/
theorem encoderMayAt_cons_iff {n : Nat} (hn : PrefixSize.Valid n) (flags v : Nat) (b : UInt8)
    (rest : List UInt8) :
    EncoderMayAt n flags v (b :: rest) ↔
      b.toNat / 2 ^ n = flags ∧
      if v < 2 ^ n - 1 then b.toNat % 2 ^ n = v ∧ rest = []
      else b.toNat % 2 ^ n = 2 ^ n - 1 ∧ isContList rest = true ∧
        contValue rest = v - (2 ^ n - 1) := by
  have hb := prefixBits_le (PrefixSize.ofValid hn) b
  simp only [PrefixSize.ofValid, prefixBits, PrefixSize.maxPrefix] at hb
  constructor
  · rintro ⟨h', hm⟩
    rw [encoderMay_cons_iff, represents_iff_shape] at hm
    obtain ⟨hr, hf⟩ := hm
    change (if b.toNat % 2 ^ n < 2 ^ n - 1 then rest = [] ∧ v = b.toNat % 2 ^ n
      else b.toNat % 2 ^ n = 2 ^ n - 1 ∧ isContList rest = true ∧
        v = 2 ^ n - 1 + contValue rest) at hr
    refine ⟨hf, ?_⟩
    split at hr
    · obtain ⟨rfl, rfl⟩ := hr
      split
      · exact ⟨rfl, rfl⟩
      · omega
    · obtain ⟨h1, h2, rfl⟩ := hr
      split
      · omega
      · exact ⟨h1, h2, by omega⟩
  · rintro ⟨hf, hr⟩
    refine ⟨hn, ?_⟩
    rw [encoderMay_cons_iff, represents_iff_shape]
    refine ⟨?_, hf⟩
    show (if b.toNat % 2 ^ n < 2 ^ n - 1 then rest = [] ∧ v = b.toNat % 2 ^ n
      else b.toNat % 2 ^ n = 2 ^ n - 1 ∧ isContList rest = true ∧ v = 2 ^ n - 1 + contValue rest)
    split at hr
    · obtain ⟨h1, rfl⟩ := hr
      split
      · exact ⟨rfl, h1.symm⟩
      · omega
    · obtain ⟨h1, h2, h3⟩ := hr
      split
      · omega
      · exact ⟨h1, h2, by omega⟩

/-! ## The continuation encoder -/

/-- The fuel of `contEncodeFuel` does not matter once it covers the value. -/
theorem contEncodeFuel_congr : ∀ (f g i : Nat), i ≤ f → i ≤ g →
    contEncodeFuel f i = contEncodeFuel g i
  | 0, 0, _, _, _ => rfl
  | 0, g + 1, i, h, _ => by
    have : i = 0 := by omega
    subst this
    simp [contEncodeFuel]
  | f + 1, 0, i, _, h => by
    have : i = 0 := by omega
    subst this
    simp [contEncodeFuel]
  | f + 1, g + 1, i, hf, hg => by
    simp only [contEncodeFuel]
    split
    · rfl
    · rw [contEncodeFuel_congr f g (i / 128) (by omega) (by omega)]

/-- RFC 7541 Section 5.1 encoding pseudocode: a value below 128 is its own
final octet. -/
theorem contEncode_of_lt {i : Nat} (h : i < 128) : contEncode i = [UInt8.ofNat i] := by
  unfold contEncode
  cases i with
  | zero => rfl
  | succ i => simp [contEncodeFuel, h]

/-- RFC 7541 Section 5.1 encoding pseudocode: otherwise the low seven bits go
first, with the continuation flag, and the rest follows. -/
theorem contEncode_of_ge {i : Nat} (h : 128 ≤ i) :
    contEncode i = UInt8.ofNat (i % 128 + 128) :: contEncode (i / 128) := by
  unfold contEncode
  obtain ⟨f, hf⟩ : ∃ f, i = f + 1 := ⟨i - 1, by omega⟩
  conv => lhs; rw [hf]
  simp only [contEncodeFuel, show ¬ f + 1 < 128 by omega, ite_false]
  rw [← hf, contEncodeFuel_congr f (i / 128) (i / 128) (by omega) (by omega)]

/-- The continuation encoder writes at most one octet more than the value. -/
theorem contEncode_length_le (i : Nat) : (contEncode i).length ≤ i + 1 := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases h : i < 128
    · rw [contEncode_of_lt h]
      simp
    · rw [contEncode_of_ge (by omega), List.length_cons]
      have := ih (i / 128) (by omega)
      omega

/-- The continuation encoder's output is a continuation list of the value. -/
theorem contEncode_spec (i : Nat) :
    isContList (contEncode i) = true ∧ contValue (contEncode i) = i :=
  let h := contEncodeFuel_props i i (Nat.le_refl _)
  ⟨h.1, h.2.1⟩

theorem readCont_cons (L : Limits) (acc m count : Nat) (b : UInt8) (bs : List UInt8) :
    readCont L acc m count (b :: bs) =
      if L.maxOctets < count + 1 ∨ L.maxValue < acc + contBits b * 2 ^ m then .decodingError
      else if contFlag b then readCont L (acc + contBits b * 2 ^ m) (m + 7) (count + 1) bs
      else .value (acc + contBits b * 2 ^ m) bs := rfl

theorem shift_split (acc c w m : Nat) :
    acc + c * 2 ^ m + w * 2 ^ (m + 7) = acc + (c + 128 * w) * 2 ^ m := by
  have h : w * 2 ^ (m + 7) = 128 * w * 2 ^ m := by
    rw [Nat.pow_add, show (2 : Nat) ^ 7 = 128 from rfl, Nat.mul_comm (2 ^ m) 128,
      ← Nat.mul_assoc, Nat.mul_comm w 128]
  rw [h, Nat.add_mul, Nat.add_assoc]

/-- What the reader reports as a value is a continuation list within the
limits, followed by the octets it did not read. -/
theorem readCont_value (L : Limits) : ∀ (acc m count : Nat) (input rest : List UInt8) (v : Nat),
    readCont L acc m count input = .value v rest →
      ∃ cs, input = cs ++ rest ∧ isContList cs = true ∧ v = acc + contValue cs * 2 ^ m ∧
        count + cs.length ≤ L.maxOctets ∧ v ≤ L.maxValue
  | _, _, _, [], _, _, h => by simp [readCont] at h
  | acc, m, count, b :: bs, rest, v, h => by
    rw [readCont_cons] at h
    split at h
    · cases h
    · rename_i fits
      split at h
      · rename_i flag
        obtain ⟨cs, rfl, hc, hv, ho, hm⟩ := readCont_value L _ _ _ bs rest v h
        refine ⟨b :: cs, rfl, ?_, ?_, ?_, hm⟩
        · cases cs with
          | nil => simp [isContList] at hc
          | cons d ds => simp [isContList, flag, hc]
        · rw [hv, shift_split]
          rfl
        · simp only [List.length_cons]
          omega
      · rename_i flag
        simp only [ContRead.value.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[b], rfl, by simp [isContList, flag], by simp [contValue], ?_, by omega⟩
        simp only [List.length_singleton]
        omega

/-- A continuation list whose value and length are within the limits reads
back as its value, leaving the octets after it. -/
theorem readCont_complete (L : Limits) : ∀ (acc m count : Nat) (cs rest : List UInt8),
    isContList cs = true → count + cs.length ≤ L.maxOctets →
      acc + contValue cs * 2 ^ m ≤ L.maxValue →
      readCont L acc m count (cs ++ rest) = .value (acc + contValue cs * 2 ^ m) rest
  | _, _, _, [], _, hc, _, _ => by simp [isContList] at hc
  | acc, m, count, [b], rest, hc, ho, hv => by
    have flag : contFlag b = false := by simpa [isContList] using hc
    simp only [List.length_singleton] at ho
    simp only [contValue, Nat.mul_zero, Nat.add_zero] at hv ⊢
    rw [List.singleton_append, readCont_cons]
    rw [ite_eq_right (by omega), flag]
    rfl
  | acc, m, count, b :: d :: ds, rest, hc, ho, hv => by
    simp only [isContList, Bool.and_eq_true] at hc
    have split : acc + contValue (b :: d :: ds) * 2 ^ m =
        acc + contBits b * 2 ^ m + contValue (d :: ds) * 2 ^ (m + 7) :=
      (shift_split acc (contBits b) (contValue (d :: ds)) m).symm
    simp only [List.length_cons] at ho
    rw [split] at hv ⊢
    rw [List.cons_append, readCont_cons, ite_eq_right (by omega), hc.1, ite_eq_left rfl]
    exact readCont_complete L _ _ _ (d :: ds) rest hc.2 (by simp only [List.length_cons]; omega) hv

end PrefixInt

end
