import PrefixIntProtoSpec

set_option autoImplicit false

/-!
# Properties of the prefix-integer spec (RFC 7541 Section 5.1)

What is proved here about the rules of `PrefixIntProtoSpec`, from those rules
alone:

* Satisfiable. `decode` is a concrete decoder written from Section 5.1. It
  meets `DecoderMust` on every input, under every limits (`decode_spec`), and
  the RFC's own encoder `rfcEncode` meets `EncoderMay` for every value
  (`rfcEncode_allowed`). The do-nothing decoder (never decides) and the
  do-nothing encoder (writes nothing) break the rules (`needMore_fails`,
  `empty_fails`).
* Wire format. Every representation an encoder may emit decodes back to its
  value under any limits it fits (`encoderMay_roundtrip`,
  `rfcEncode_roundtrip`); a decoder reports a value exactly when the input
  starts with a representation of that value within the limits
  (`decoderMust_value_iff`); a representation has one value
  (`represents_functional`) and an input has one allowed outcome
  (`decoderMust_unique`); a decided outcome does not change when more octets
  arrive (`decoderMust_extend`).
* RFC 9204 Section 4.1.1: limits that meet `QpackLimits` exist, and under any
  such limits every value up to 62 bits decodes (`qpackLimits_satisfiable`,
  `qpack_decodes_62_bits`).
-/

namespace PrefixInt.Properties

open PrefixInt

/-! ## Facts about the representation -/

theorem maxPrefix_pos (N : PrefixSize) : 1 ≤ N.maxPrefix := by
  have h : 2 ^ 1 ≤ 2 ^ N.n := Nat.pow_le_pow_right (by decide) N.one_le
  unfold PrefixSize.maxPrefix
  simp at h
  omega

theorem maxPrefix_le (N : PrefixSize) : N.maxPrefix ≤ 255 := by
  have h : 2 ^ N.n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) N.le_eight
  unfold PrefixSize.maxPrefix
  simp at h
  omega

/-- A first octet whose prefix is not all ones: Section 5.1, Figure 2. -/
theorem represents_cons_of_lt {N : PrefixSize} {b : UInt8} (hp : prefixBits N b < N.maxPrefix)
    (rest : List UInt8) (v : Nat) :
    Represents N (b :: rest) v ↔ rest = [] ∧ v = prefixBits N b := by
  rw [represents_iff_shape]
  simp only [RepresentsShape, ite_eq_left hp]

/-- A first octet whose prefix is all ones: Section 5.1, Figure 3. -/
theorem represents_cons_of_not_lt {N : PrefixSize} {b : UInt8} (hp : ¬ prefixBits N b < N.maxPrefix)
    (rest : List UInt8) (v : Nat) :
    Represents N (b :: rest) v ↔
      prefixBits N b = N.maxPrefix ∧ isContList rest = true ∧ v = N.maxPrefix + contValue rest := by
  rw [represents_iff_shape]
  simp only [RepresentsShape, ite_eq_right hp]

theorem represents_ne_nil {N : PrefixSize} {v : Nat} : ¬ Represents N [] v := by
  rw [represents_iff_shape]
  exact id

theorem represents_length_pos {N : PrefixSize} {rep : List UInt8} {v : Nat}
    (h : Represents N rep v) : 0 < rep.length := by
  cases rep with
  | nil => exact absurd h represents_ne_nil
  | cons _ _ => simp

/-- The octet 0x00 is the value 0 at every prefix size. -/
theorem zero_represents (N : PrefixSize) : Represents N [0] 0 := by
  have hp : prefixBits N 0 = 0 := by simp [prefixBits]
  have := Represents.inPrefix (N := N) 0 (by rw [hp]; exact maxPrefix_pos N)
  rwa [hp] at this

/-- RFC 7541 Section 5.1: a representation has one value. -/
theorem represents_functional {N : PrefixSize} {rep : List UInt8} {v₁ v₂ : Nat}
    (h₁ : Represents N rep v₁) (h₂ : Represents N rep v₂) : v₁ = v₂ :=
  (represents_prefix_unique N h₁ h₂ (s₁ := []) (s₂ := []) rfl).2

/-! ## Continuation lists -/

/-- Every octet carries the continuation flag: a continuation list that has
not reached its last octet. -/
def AllFlagged (l : List UInt8) : Prop := ∀ x ∈ l, contFlag x = true

/-- The octets up to and including the first one whose continuation flag is
clear: the continuation list at the front of `l`, if `l` holds a whole one. -/
def firstCont : List UInt8 → Option (List UInt8)
  | [] => none
  | c :: cs => if contFlag c then (firstCont cs).map (c :: ·) else some [c]

theorem allFlagged_not_cont : ∀ (l : List UInt8), AllFlagged l → isContList l = false
  | [], _ => rfl
  | [c], h => by simp [isContList, h c (by simp)]
  | c :: d :: r, h => by
    simp only [isContList, Bool.and_eq_false_iff]
    right
    exact allFlagged_not_cont (d :: r) (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem isContList_append_zero : ∀ (l : List UInt8), AllFlagged l → isContList (l ++ [0]) = true
  | [], _ => by decide
  | [c], h => by simp [isContList, h c (by simp)]; decide
  | c :: d :: r, h => by
    have ih := isContList_append_zero (d :: r) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.cons_append] at ih ⊢
    simp [isContList, h c (by simp), ih]

theorem contValue_append_zero : ∀ (l : List UInt8), contValue (l ++ [0]) = contValue l
  | [] => by decide
  | c :: l => by simp only [List.cons_append, contValue, contValue_append_zero l]

theorem contValue_le_append : ∀ (l e : List UInt8), contValue l ≤ contValue (l ++ e)
  | [], _ => Nat.zero_le _
  | c :: l, e => by
    have := contValue_le_append l e
    simp only [List.cons_append, contValue]
    omega

theorem firstCont_append : ∀ (c rest : List UInt8), isContList c = true →
    firstCont (c ++ rest) = some c
  | [], _, h => by simp [isContList] at h
  | [c], rest, h => by
    have : contFlag c = false := by simpa [isContList] using h
    simp [firstCont, this]
  | c :: d :: r, rest, h => by
    simp only [isContList, Bool.and_eq_true] at h
    have ih := firstCont_append (d :: r) rest h.2
    simp only [List.cons_append] at ih ⊢
    show (if contFlag c = true then (firstCont (d :: (r ++ rest))).map (c :: ·) else some [c]) =
      some (c :: d :: r)
    rw [ite_eq_left h.1, ih]
    rfl

theorem firstCont_some : ∀ (l c : List UInt8), firstCont l = some c →
    isContList c = true ∧ ∃ rest, l = c ++ rest
  | [], _, h => by simp [firstCont] at h
  | x :: xs, c, h => by
    simp only [firstCont] at h
    by_cases hx : contFlag x = true
    · rw [ite_eq_left hx] at h
      cases hxs : firstCont xs with
      | none => rw [hxs] at h; simp at h
      | some c' =>
        rw [hxs] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hc', rest, hl⟩ := firstCont_some xs c' hxs
        refine ⟨?_, rest, by simp [hl]⟩
        cases c' with
        | nil => simp [isContList] at hc'
        | cons d ds => simp [isContList, hx, hc']
    · rw [ite_eq_right hx] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨by simpa [isContList] using hx, xs, rfl⟩

theorem firstCont_none : ∀ (l : List UInt8), firstCont l = none → AllFlagged l
  | [], _ => fun _ hx => absurd hx (List.not_mem_nil)
  | x :: xs, h => by
    simp only [firstCont] at h
    by_cases hx : contFlag x = true
    · rw [ite_eq_left hx] at h
      have hxs : firstCont xs = none := by
        cases hc : firstCont xs with
        | none => rfl
        | some c => rw [hc] at h; simp at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact firstCont_none xs hxs y hy
    · rw [ite_eq_right hx] at h
      simp at h

/-! ## Equivalent forms of the decoder rule -/

instance (L : Limits) (rep : List UInt8) (v : Nat) : Decidable (Within L rep v) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem decoderMust_of_rep_within {N : PrefixSize} {L : Limits} {input rep rest : List UInt8}
    {v : Nat} (he : input = rep ++ rest) (hr : Represents N rep v) (hw : Within L rep v) :
    DecoderMust N L input (.value v rep.length) := by
  refine ⟨fun rep' v' rest' he' hr' => ?_, fun hn => absurd ⟨rep, v, rest, he, hr⟩ hn⟩
  obtain ⟨h1, h2⟩ := represents_prefix_unique N hr hr' (he.symm.trans he')
  subst h1; subst h2
  exact ⟨fun _ => rfl, fun hw' => absurd hw hw'⟩

theorem decoderMust_of_rep_over {N : PrefixSize} {L : Limits} {input rep rest : List UInt8}
    {v : Nat} (he : input = rep ++ rest) (hr : Represents N rep v) (hw : ¬ Within L rep v) :
    DecoderMust N L input .decodingError := by
  refine ⟨fun rep' v' rest' he' hr' => ?_, fun hn => absurd ⟨rep, v, rest, he, hr⟩ hn⟩
  obtain ⟨h1, h2⟩ := represents_prefix_unique N hr hr' (he.symm.trans he')
  subst h1; subst h2
  exact ⟨fun hw' => absurd hw' hw, fun _ => rfl⟩

/-- Some way of finishing `input` gives a representation within `L`. -/
def Completable (N : PrefixSize) (L : Limits) (input : List UInt8) : Prop :=
  ∃ ext v, Represents N (input ++ ext) v ∧ Within L (input ++ ext) v

theorem decoderMust_of_noRep_more {N : PrefixSize} {L : Limits} {input : List UInt8}
    (hn : ¬ HasRep N input) (hc : Completable N L input) :
    DecoderMust N L input .needMore := by
  refine ⟨fun rep v rest he hr => absurd ⟨rep, v, rest, he, hr⟩ hn, fun _ => ⟨fun _ => rfl, ?_⟩⟩
  intro hall
  obtain ⟨ext, v, hr, hw⟩ := hc
  exact absurd hw (hall ext v hr)

theorem decoderMust_of_noRep_over {N : PrefixSize} {L : Limits} {input : List UInt8}
    (hn : ¬ HasRep N input) (hc : ¬ Completable N L input) :
    DecoderMust N L input .decodingError :=
  ⟨fun rep v rest he hr => absurd ⟨rep, v, rest, he, hr⟩ hn,
    fun _ => ⟨fun hex => absurd hex hc, fun _ => rfl⟩⟩

/-- Wire format, one meaning: the decoder rule allows exactly one outcome for
every input. -/
theorem decoderMust_unique {N : PrefixSize} {L : Limits} {input : List UInt8} {o₁ o₂ : Outcome}
    (h₁ : DecoderMust N L input o₁) (h₂ : DecoderMust N L input o₂) : o₁ = o₂ := by
  by_cases hr : HasRep N input
  · obtain ⟨rep, v, rest, he, hrep⟩ := hr
    by_cases hw : Within L rep v
    · rw [(h₁.1 rep v rest he hrep).1 hw, (h₂.1 rep v rest he hrep).1 hw]
    · rw [(h₁.1 rep v rest he hrep).2 hw, (h₂.1 rep v rest he hrep).2 hw]
  · by_cases hc : Completable N L input
    · rw [(h₁.2 hr).1 hc, (h₂.2 hr).1 hc]
    · have hall : ∀ ext v, Represents N (input ++ ext) v → ¬ Within L (input ++ ext) v :=
        fun ext v hrep hw => hc ⟨ext, v, hrep, hw⟩
      rw [(h₁.2 hr).2 hall, (h₂.2 hr).2 hall]

/-- Wire format: a decoder reports a value exactly when the input starts with
a representation of that value within the limits, and then it reports that
representation's length. -/
theorem decoderMust_value_iff {N : PrefixSize} {L : Limits} {input : List UInt8} {o : Outcome}
    (ho : DecoderMust N L input o) (v u : Nat) :
    o = .value v u ↔
      ∃ rep rest, input = rep ++ rest ∧ Represents N rep v ∧ Within L rep v ∧ u = rep.length := by
  constructor
  · intro hov
    subst hov
    by_cases hr : HasRep N input
    · obtain ⟨rep, v', rest, he, hrep⟩ := hr
      by_cases hw : Within L rep v'
      · have := decoderMust_unique ho (decoderMust_of_rep_within he hrep hw)
        simp only [Outcome.value.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact ⟨rep, rest, he, hrep, hw, rfl⟩
      · have := decoderMust_unique ho (decoderMust_of_rep_over he hrep hw)
        cases this
    · by_cases hc : Completable N L input
      · cases decoderMust_unique ho (decoderMust_of_noRep_more hr hc)
      · cases decoderMust_unique ho (decoderMust_of_noRep_over hr hc)
  · rintro ⟨rep, rest, he, hrep, hw, rfl⟩
    exact decoderMust_unique ho (decoderMust_of_rep_within he hrep hw)

/-- A decided outcome stays decided: once a decoder may report a value or the
decoding error for some octets, it must report the same whatever octets
follow. So a decoder can decide as soon as it has those octets. -/
theorem decoderMust_extend {N : PrefixSize} {L : Limits} {p : List UInt8} {o : Outcome}
    (ho : DecoderMust N L p o) (hd : o ≠ .needMore) (q : List UInt8) :
    DecoderMust N L (p ++ q) o := by
  by_cases hr : HasRep N p
  · obtain ⟨rep, v, rest, he, hrep⟩ := hr
    have he' : p ++ q = rep ++ (rest ++ q) := by rw [he, List.append_assoc]
    by_cases hw : Within L rep v
    · rw [(ho.1 rep v rest he hrep).1 hw]
      exact decoderMust_of_rep_within he' hrep hw
    · rw [(ho.1 rep v rest he hrep).2 hw]
      exact decoderMust_of_rep_over he' hrep hw
  · have hc : ¬ Completable N L p := fun hc => hd ((ho.2 hr).1 hc)
    have hall : ∀ ext v, Represents N (p ++ ext) v → ¬ Within L (p ++ ext) v :=
      fun ext v hrep hw => hc ⟨ext, v, hrep, hw⟩
    rw [(ho.2 hr).2 hall]
    by_cases hr' : HasRep N (p ++ q)
    · obtain ⟨rep, v, rest, he, hrep⟩ := hr'
      rcases List.append_eq_append_iff.mp he with ⟨c', hrep', _⟩ | ⟨a', hp, _⟩
      · subst hrep'
        exact decoderMust_of_rep_over he hrep (hall c' v hrep)
      · exact absurd ⟨rep, v, a', hp, hrep⟩ hr
    · refine decoderMust_of_noRep_over hr' ?_
      rintro ⟨ext, v, hrep, hw⟩
      rw [List.append_assoc] at hrep hw
      exact hall (q ++ ext) v hrep hw

/-! ## A decoder that meets the rule -/

/-- A decoder written from RFC 7541 Section 5.1 and Section 7.4. A first octet
whose prefix is below 2^N-1 is the whole integer (Figure 2). Otherwise the
continuation octets run up to the first one with its flag clear (Figure 3);
the value is their little-endian base-128 sum plus 2^N-1. Over either limit
is the decoding error; input that ends inside the continuation octets needs
more only while the smallest way to finish it (one 0x00 octet) stays within
both limits. -/
def decode (N : PrefixSize) (L : Limits) : List UInt8 → Outcome
  | [] => if 1 ≤ L.maxOctets then .needMore else .decodingError
  | b :: cs =>
    if prefixBits N b < N.maxPrefix then
      if prefixBits N b ≤ L.maxValue ∧ 1 ≤ L.maxOctets then .value (prefixBits N b) 1
      else .decodingError
    else
      match firstCont cs with
      | some c =>
        if N.maxPrefix + contValue c ≤ L.maxValue ∧ c.length + 1 ≤ L.maxOctets then
          .value (N.maxPrefix + contValue c) (c.length + 1)
        else .decodingError
      | none =>
        if N.maxPrefix + contValue cs ≤ L.maxValue ∧ cs.length + 2 ≤ L.maxOctets then .needMore
        else .decodingError

theorem noRep_nil (N : PrefixSize) : ¬ HasRep N [] := by
  rintro ⟨rep, v, rest, he, hr⟩
  have := represents_length_pos hr
  have := congrArg List.length he
  simp at this
  omega

theorem completable_nil_iff (N : PrefixSize) (L : Limits) :
    Completable N L [] ↔ 1 ≤ L.maxOctets := by
  constructor
  · rintro ⟨ext, v, hr, hw⟩
    have := represents_length_pos hr
    have := hw.2
    omega
  · intro h
    exact ⟨[0], 0, zero_represents N, Nat.zero_le _, by simpa using h⟩

theorem noRep_flagged {N : PrefixSize} {b : UInt8} {cs : List UInt8}
    (hp : ¬ prefixBits N b < N.maxPrefix) (hf : firstCont cs = none) : ¬ HasRep N (b :: cs) := by
  rintro ⟨rep, v, rest, he, hr⟩
  cases rep with
  | nil => exact represents_ne_nil hr
  | cons r rr =>
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hc := ((represents_cons_of_not_lt hp rr v).mp hr).2.1
    rw [firstCont_append rr rest hc] at hf
    cases hf

theorem completable_flagged_iff {N : PrefixSize} (L : Limits) {b : UInt8} {cs : List UInt8}
    (hp : ¬ prefixBits N b < N.maxPrefix) (hf : AllFlagged cs) :
    Completable N L (b :: cs) ↔
      N.maxPrefix + contValue cs ≤ L.maxValue ∧ cs.length + 2 ≤ L.maxOctets := by
  have hpe : prefixBits N b = N.maxPrefix := by
    have := prefixBits_le N b
    omega
  constructor
  · rintro ⟨ext, v, hr, hw⟩
    rw [List.cons_append, represents_cons_of_not_lt hp] at hr
    obtain ⟨_, hc, rfl⟩ := hr
    have hne : ext ≠ [] := by
      rintro rfl
      rw [List.append_nil, allFlagged_not_cont cs hf] at hc
      cases hc
    have hlen : 1 ≤ ext.length := by
      cases ext with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    have hle := contValue_le_append cs ext
    obtain ⟨hv, ho⟩ := hw
    simp only [List.cons_append, List.length_cons, List.length_append] at ho
    exact ⟨by omega, by omega⟩
  · rintro ⟨hv, ho⟩
    refine ⟨[0], N.maxPrefix + contValue cs, ?_, ?_⟩
    · rw [List.cons_append, represents_cons_of_not_lt hp]
      exact ⟨hpe, isContList_append_zero cs hf, by rw [contValue_append_zero]⟩
    · refine ⟨hv, ?_⟩
      simp only [List.cons_append, List.length_cons, List.length_append]
      omega

/-- Satisfiable, the decoder rule: `decode` meets `DecoderMust` on every
input, for every prefix size and every limits. -/
theorem decode_spec (N : PrefixSize) (L : Limits) (input : List UInt8) :
    DecoderMust N L input (decode N L input) := by
  match input with
  | [] =>
    by_cases h1 : 1 ≤ L.maxOctets
    · simp only [decode, h1, ite_true]
      exact decoderMust_of_noRep_more (noRep_nil N) ((completable_nil_iff N L).mpr h1)
    · simp only [decode, h1, ite_false]
      exact decoderMust_of_noRep_over (noRep_nil N) (fun hc => h1 ((completable_nil_iff N L).mp hc))
  | b :: cs =>
    by_cases hp : prefixBits N b < N.maxPrefix
    · have hr : Represents N [b] (prefixBits N b) := Represents.inPrefix b hp
      have he : b :: cs = [b] ++ cs := rfl
      by_cases hw : prefixBits N b ≤ L.maxValue ∧ 1 ≤ L.maxOctets
      · simp only [decode, hp, ite_true, hw, and_self]
        exact decoderMust_of_rep_within he hr hw
      · simp only [decode, hp, ite_true, ite_eq_right hw]
        exact decoderMust_of_rep_over he hr hw
    · cases hf : firstCont cs with
      | some c =>
        obtain ⟨hc, rest, hcs⟩ := firstCont_some cs c hf
        have hpe : prefixBits N b = N.maxPrefix := by
          have := prefixBits_le N b
          omega
        have hr : Represents N (b :: c) (N.maxPrefix + contValue c) :=
          (represents_cons_of_not_lt hp c _).mpr ⟨hpe, hc, rfl⟩
        have he : b :: cs = (b :: c) ++ rest := by rw [hcs]; rfl
        have hwi : Within L (b :: c) (N.maxPrefix + contValue c) ↔
            N.maxPrefix + contValue c ≤ L.maxValue ∧ c.length + 1 ≤ L.maxOctets := by
          simp [Within]
        by_cases hw : N.maxPrefix + contValue c ≤ L.maxValue ∧ c.length + 1 ≤ L.maxOctets
        · simp only [decode, hp, ite_false, hf, hw, and_self, ite_true]
          have := decoderMust_of_rep_within he hr (hwi.mpr hw)
          simpa using this
        · simp only [decode, hp, ite_false, hf, ite_eq_right hw]
          exact decoderMust_of_rep_over he hr (fun h => hw (hwi.mp h))
      | none =>
        have hn := noRep_flagged hp hf
        have hci := completable_flagged_iff L hp (firstCont_none cs hf)
        by_cases hw : N.maxPrefix + contValue cs ≤ L.maxValue ∧ cs.length + 2 ≤ L.maxOctets
        · simp only [decode, hp, ite_false, hf, hw, and_self, ite_true]
          exact decoderMust_of_noRep_more hn (hci.mpr hw)
        · simp only [decode, hp, ite_false, hf, ite_eq_right hw]
          exact decoderMust_of_noRep_over hn (fun h => hw (hci.mp h))

/-- When `decode` reports a value, the representation is at the front of the
input: every shorter piece of it still needs more, and the piece of the
reported length gives the same value. -/
theorem decode_value_front {N : PrefixSize} {L : Limits} {p : List UInt8} {v u : Nat}
    (h : decode N L p = .value v u) :
    u ≤ p.length ∧ decode N L (p.take u) = .value v u ∧
      ∀ j, j < u → decode N L (p.take j) = .needMore := by
  obtain ⟨rep, rest, he, hrep, hw, rfl⟩ := (decoderMust_value_iff (decode_spec N L p) v u).mp h
  have htake : p.take rep.length = rep := by rw [he]; simp
  refine ⟨by rw [he]; simp, ?_, ?_⟩
  · rw [htake]
    exact decoderMust_unique (decode_spec N L rep)
      (decoderMust_of_rep_within (rest := []) (by simp) hrep hw)
  · intro j hj
    have hpj : p.take j = rep.take j := by
      rw [he, List.take_append_of_le_length (by omega)]
    rw [hpj]
    have hn : ¬ HasRep N (rep.take j) := by
      rintro ⟨r', v', s', he', hr'⟩
      have hfull : r' ++ (s' ++ rep.drop j ++ rest) = rep ++ rest := by
        rw [← List.append_assoc, ← List.append_assoc, ← he', List.take_append_drop]
      obtain ⟨hrr, -⟩ := represents_prefix_unique N hr' hrep hfull
      have hl := congrArg List.length he'
      rw [hrr, List.length_append, List.length_take] at hl
      omega
    have hc : Completable N L (rep.take j) := ⟨rep.drop j, v, by rw [List.take_append_drop]; exact hrep,
      by rw [List.take_append_drop]; exact hw⟩
    exact decoderMust_unique (decode_spec N L _) (decoderMust_of_noRep_more hn hc)

/-! ## Satisfiable, and not by doing nothing -/

/-- The decoder does real work: it decodes the Appendix C.1.2 example, 1337
with a 5-bit prefix, and reports its three octets even when more follow. -/
example : decode N5 ⟨2000, 3⟩ [0x1f, 0x9a, 0x0a, 0xff] = .value 1337 3 := by decide

/-- The do-nothing decoder, which never decides, breaks Section 5.1: under an
octet limit of 0 the octet 0x00 is an encoding over the limit, a decoding
error. -/
theorem needMore_fails : ¬ DecoderMust N8 ⟨0, 0⟩ [0x00] .needMore := by
  intro hd
  have hr : Represents N8 [0x00] 0 := zero_represents N8
  have := (hd.1 [0x00] 0 [] rfl hr).2 (by simp [Within])
  simp at this

/-- The do-nothing encoder, which writes nothing, breaks Section 5.1: no value
is represented by zero octets. -/
theorem empty_fails (N : PrefixSize) (flags v : Nat) : ¬ EncoderMay N flags v [] := by
  rintro ⟨-, b, rest, h, -⟩
  cases h

/-! ## Wire format: encode then decode -/

/-- Every output an encoder may emit decodes back to its value, under any
limits it fits, whatever octets follow it. -/
theorem encoderMay_roundtrip {N : PrefixSize} {L : Limits} {flags v : Nat} {out : List UInt8}
    (h : EncoderMay N flags v out) (hw : Within L out v) (rest : List UInt8) {o : Outcome}
    (ho : DecoderMust N L (out ++ rest) o) : o = .value v out.length :=
  (ho.1 out v rest rfl h.1).1 hw

/-- An output over the limits is the decoding error, whatever follows. -/
theorem encoderMay_over {N : PrefixSize} {L : Limits} {flags v : Nat} {out : List UInt8}
    (h : EncoderMay N flags v out) (hw : ¬ Within L out v) (rest : List UInt8) {o : Outcome}
    (ho : DecoderMust N L (out ++ rest) o) : o = .decodingError :=
  (ho.1 out v rest rfl h.1).2 hw

/-- The RFC's encoder followed by `decode` gives back the value. -/
theorem rfcEncode_roundtrip {N : PrefixSize} {L : Limits} {flags v : Nat} (hf : FlagsFit N flags)
    (hw : Within L (rfcEncode N flags v) v) (rest : List UInt8) :
    decode N L (rfcEncode N flags v ++ rest) = .value v (rfcEncode N flags v).length :=
  encoderMay_roundtrip (rfcEncode_allowed N flags v hf).1 hw rest (decode_spec N L _)

/-! ## RFC 9204 Section 4.1.1: 62-bit integers -/

theorem contEncode_ne_nil (i : Nat) : contEncode i ≠ [] := by
  intro h
  have := (contEncode_spec i).1
  rw [h] at this
  cases this

theorem contEncode_length_mono : ∀ (i j : Nat), i ≤ j → (contEncode i).length ≤ (contEncode j).length := by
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

theorem rfcEncode_length_flags (N : PrefixSize) (f g v : Nat) :
    (rfcEncode N f v).length = (rfcEncode N g v).length := by
  unfold rfcEncode
  by_cases hv : v < N.maxPrefix <;> simp [hv]

theorem rfcEncode_length_mono (N : PrefixSize) (f : Nat) {v w : Nat} (h : v ≤ w) :
    (rfcEncode N f v).length ≤ (rfcEncode N 0 w).length := by
  rw [rfcEncode_length_flags N f 0 v]
  unfold rfcEncode
  by_cases hv : v < N.maxPrefix
  · simp only [hv, ite_true, List.length_singleton]
    split <;> simp
  · have hw : ¬ w < N.maxPrefix := by omega
    simp only [hv, hw, ite_false, List.length_cons]
    have := contEncode_length_mono (v - N.maxPrefix) (w - N.maxPrefix) (by omega)
    omega

/-- Limits that meet the QPACK floor exist, with finite bounds. -/
theorem qpackLimits_satisfiable (N : PrefixSize) :
    QpackLimits N ⟨2 ^ 62 - 1, (rfcEncode N 0 (2 ^ 62 - 1)).length⟩ :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- RFC 9204 Section 4.1.1: under any limits that meet `QpackLimits`, every
value up to and including 62 bits, written by the RFC's encoder with any
flag bits, decodes back; and so it does for every decoder that meets
`DecoderMust`. -/
theorem qpack_decodes_62_bits {N : PrefixSize} {L : Limits} (hL : QpackLimits N L)
    {flags v : Nat} (hf : FlagsFit N flags) (hv : v < 2 ^ 62) (rest : List UInt8) {o : Outcome}
    (ho : DecoderMust N L (rfcEncode N flags v ++ rest) o) :
    o = .value v (rfcEncode N flags v).length := by
  refine encoderMay_roundtrip (rfcEncode_allowed N flags v hf).1 ⟨by have := hL.1; omega, ?_⟩ rest ho
  have := rfcEncode_length_mono N flags (v := v) (w := 2 ^ 62 - 1) (by omega)
  have := hL.2
  omega

end PrefixInt.Properties
