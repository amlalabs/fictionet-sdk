module
/-
# Prefix integers: RFC 7541 Section 5.1

## MUST and MUST NOT coverage

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 7541 §5.1 | Reject integer values above the implementation limit. | `Within`, `DecoderMust` |
| 7541 §5.1 | Reject integer encodings above the implementation octet limit, including redundant zero groups. | `Within`, `DecoderMust` |
| 9204 §4.1.1 | A QPACK decoder supports integers through 62 bits. | `QpackLimits`, `DecoderMust` |

This file states the HPACK integer representation (RFC 7541, "HPACK: Header
Compression for HTTP/2", Section 5.1) in Lean, from the RFC text alone. It
imports no translation of any implementation, so it can judge one.

## What the RFC says, and where each rule lives here

* Section 5.1, paragraph 1: an integer is a prefix of N bits that fills the
  current octet, plus an optional list of octets. The representation can
  start anywhere within an octet and always finishes at the end of an octet.
  Here: the first octet's high `8 - N` bits belong to the enclosing
  representation (`flagBits`); the low `N` bits are the prefix
  (`prefixBits`). The integer ends at an octet boundary because a
  representation is a whole list of octets (`Represents`).
* Section 5.1: "The prefix size, N, is always between 1 and 8 bits."
  Here: `PrefixSize`.
* Section 5.1, Figure 2: a value strictly less than 2^N-1 is encoded within
  the N-bit prefix. Here: `Represents.inPrefix`.
* Section 5.1, Figure 3: otherwise every prefix bit is 1, and the value
  decreased by 2^N-1 is encoded in one or more octets. The most significant
  bit of each octet is a continuation flag, 1 on every octet but the last.
  The low seven bits carry the decreased value, least significant group
  first. Here: `isContList`, `contValue`, `Represents.extended`.
* Section 5.1, decoding paragraph and pseudocode: the octets are read in
  reverse order, the flag bit removed, the groups concatenated, and 2^N-1
  added. Here: `contValue` (little-endian base-128 sum) plus `maxPrefix`.
* Section 5.1, final paragraph: the representation allows values of
  indefinite size, an encoder may send any number of zero groups, and
  "Integer encodings that exceed implementation limits -- in value or octet
  length -- MUST be treated as decoding errors. Different limits can be set
  for each of the different uses of integers." Section 7.4: an
  implementation has to set a limit for the values it accepts and for the
  encoded length. Here: `Limits`, `DecoderMust`. Non-minimal encodings
  (trailing zero groups) are valid representations, so a decoder must accept
  them when they are within its limits; it may refuse them only through the
  octet-length limit.
* Section 5.1, encoding pseudocode: the RFC's own encoder. It is one allowed
  encoder output, the minimal one. The RFC does not require minimality from
  an encoder (it says an encoder can send zero values), so the encoder rule
  `EncoderMay` is a relation that allows every valid representation of the
  value with the caller's flag bits. Here: `rfcEncode`, `IsMinimal`.
* Appendix C.1: the three worked examples, checked below.

## Scope

The whole of Section 5.1 and the integer part of Section 7.4.

Left out, each with its reason:
* Section 5.2 (string literals) and Appendix B (Huffman code): a separate
  primitive with its own rules; it is not part of the integer
  representation.
* The rules on particular integer uses (Section 6.1, "The index value of 0
  is not used"; Section 6.3, the dynamic table size update bound; index
  range checks against the tables in Section 2.3.3): they are rules of the
  HPACK representations that carry an integer, not of the integer encoding.
  They belong to an HPACK spec, which uses this one with its own `Limits`
  per use.
* The mapping of an HPACK decoding error to the HTTP/2 connection error
  COMPRESSION_ERROR: that is RFC 9113 (formerly RFC 7540), not RFC 7541.
  RFC 7541 defines one error, the decoding error (`Outcome.decodingError`).
* QPACK (RFC 9204 Section 4.1.1) uses this representation unchanged, with
  some prefix sizes HPACK does not use, and adds one rule on top: "QPACK
  implementations MUST be able to decode integers up to and including 62
  bits long." So a QPACK decoder may not choose its `Limits` freely: its
  value limit must be at least 2^62-1, and its octet-length limit must admit
  at least the minimal representation of every such value. That floor is
  stated here as `QpackLimits`; the rest of QPACK belongs to its own spec.
-/

@[expose] public section

namespace PrefixInt

/-! ## Octets and the prefix -/

/-- RFC 7541 Section 5.1: "The prefix size, N, is always between 1 and 8
bits. An integer starting at an octet boundary will have an 8-bit prefix." -/
structure PrefixSize where
  n : Nat
  one_le : 1 ≤ n
  le_eight : n ≤ 8

/-- RFC 7541 Section 5.1: 2^N-1, the value of an all-ones N-bit prefix, which
marks that continuation octets follow. -/
def PrefixSize.maxPrefix (N : PrefixSize) : Nat := 2 ^ N.n - 1

/-- RFC 7541 Section 5.1, Figure 2 and Figure 3: the low N bits of the first
octet are the prefix. -/
def prefixBits (N : PrefixSize) (b : UInt8) : Nat := b.toNat % 2 ^ N.n

/-- RFC 7541 Section 5.1, Figure 2 and Figure 3 (the bits drawn as "?"): the
high `8 - N` bits of the first octet belong to whatever representation holds
the integer. They are not part of the integer's value. -/
def flagBits (N : PrefixSize) (b : UInt8) : Nat := b.toNat / 2 ^ N.n

/-- RFC 7541 Section 5.1: "The most significant bit of each octet is used as
a continuation flag." -/
def contFlag (b : UInt8) : Bool := decide (128 ≤ b.toNat)

/-- RFC 7541 Section 5.1: "The remaining bits of the octets are used to
encode the decreased value." The low seven bits of a continuation octet. -/
def contBits (b : UInt8) : Nat := b.toNat % 128

/-- RFC 7541 Section 5.1: the continuation octets are "a list of one or more
octets"; the flag "is set to 1 except for the last octet in the list". So a
continuation list is non-empty, every octet but the last has the flag set,
and the last has it clear. -/
def isContList : List UInt8 → Bool
  | [] => false
  | [c] => !contFlag c
  | c :: d :: rest => contFlag c && isContList (d :: rest)

/-- RFC 7541 Section 5.1: "Decoding the integer value from the list of octets
starts by reversing the order of the octets in the list. Then, for each
octet, its most significant bit is removed. The remaining bits of the octets
are concatenated". The first octet in the list holds the least significant
seven bits (Figure 3: "LSB" first, "MSB" last; pseudocode: `I + (B & 127) *
2^M` with M growing by 7). -/
def contValue : List UInt8 → Nat
  | [] => 0
  | c :: cs => contBits c + 128 * contValue cs

/-! ## Valid representations -/

/-- RFC 7541 Section 5.1: `Represents N rep v` holds when the octet string
`rep` is exactly one integer representation with prefix size `N` and value
`v`. The flag bits of the first octet may be anything; they do not change
the value. -/
inductive Represents (N : PrefixSize) : List UInt8 → Nat → Prop
  /-- Section 5.1, Figure 2: "If the integer value is small enough, i.e.,
  strictly less than 2^N-1, it is encoded within the N-bit prefix." -/
  | inPrefix (b : UInt8) (h : prefixBits N b < N.maxPrefix) :
      Represents N [b] (prefixBits N b)
  /-- Section 5.1, Figure 3: "Otherwise, all the bits of the prefix are set
  to 1, and the value, decreased by 2^N-1, is encoded using a list of one or
  more octets." The value is the continuation value "increased by 2^N-1". -/
  | extended (b : UInt8) (cs : List UInt8) (h : prefixBits N b = N.maxPrefix)
      (hc : isContList cs = true) :
      Represents N (b :: cs) (N.maxPrefix + contValue cs)

/-- Minimal form: the representation carries no trailing zero groups. A
representation of one or two octets is always minimal; a longer one is
minimal when its last octet is not 0x00. The RFC's encoding pseudocode
produces this form; Section 5.1 notes that an encoder can instead "send a
large number of zero values", so minimality is not required of an
encoder. -/
def IsMinimal (rep : List UInt8) : Prop :=
  rep.length ≤ 2 ∨ rep.getLast? ≠ some 0

/-! ## Encoder -/

/-- The flag bits a caller hands the encoder must fit in the `8 - N` bits
above the prefix (Section 5.1, Figure 2 and Figure 3). -/
def FlagsFit (N : PrefixSize) (flags : Nat) : Prop := flags < 2 ^ (8 - N.n)

/-- RFC 7541 Section 5.1, encoder rule. An encoder asked for value `v`, with
prefix size `N` and the enclosing representation's flag bits `flags`, may
emit `out` exactly when `out` is a representation of `v` and its first octet
carries `flags` in its high `8 - N` bits. Every such `out` is allowed,
including non-minimal ones (Section 5.1: "It is also possible for an
encoder to send a large number of zero values"). A value below 2^N-1 has
exactly one such representation, the single prefix octet (Figure 2). -/
def EncoderMay (N : PrefixSize) (flags v : Nat) (out : List UInt8) : Prop :=
  Represents N out v ∧ ∃ b rest, out = b :: rest ∧ flagBits N b = flags

/-- RFC 7541 Section 5.1 encoding pseudocode, the continuation part:
```
while I >= 128
     encode (I % 128 + 128) on 8 bits
     I = I / 128
encode I on 8 bits
```
`fuel` bounds the loop; `contEncode` passes `I` itself, which is enough
since I / 128 < I whenever I ≥ 128. -/
def contEncodeFuel : Nat → Nat → List UInt8
  | 0, i => [UInt8.ofNat i]
  | f + 1, i =>
    if i < 128 then [UInt8.ofNat i]
    else UInt8.ofNat (i % 128 + 128) :: contEncodeFuel f (i / 128)

def contEncode (i : Nat) : List UInt8 := contEncodeFuel i i

/-- RFC 7541 Section 5.1 encoding pseudocode:
```
if I < 2^N - 1, encode I on N bits
else
    encode (2^N - 1) on N bits
    I = I - (2^N - 1)
    ...
```
with the caller's flag bits above the prefix. -/
def rfcEncode (N : PrefixSize) (flags v : Nat) : List UInt8 :=
  if v < N.maxPrefix then [UInt8.ofNat (flags * 2 ^ N.n + v)]
  else UInt8.ofNat (flags * 2 ^ N.n + N.maxPrefix) :: contEncode (v - N.maxPrefix)

/-! ## Decoder -/

/-- RFC 7541 Section 5.1 and Section 7.4: the limits an implementation sets
for one use of an integer: the largest value it accepts and the largest
encoded length, in octets, counting the prefix octet. Section 5.1:
"Different limits can be set for each of the different uses of integers". -/
structure Limits where
  maxValue : Nat
  maxOctets : Nat

/-- A representation is within the limits when neither its value nor its
octet length exceeds them. -/
def Within (L : Limits) (rep : List UInt8) (v : Nat) : Prop :=
  v ≤ L.maxValue ∧ rep.length ≤ L.maxOctets

/-- What a decoder reports when handed the octets that start at an integer
representation. -/
inductive Outcome where
  /-- The integer's value and the number of octets its representation used. -/
  | value (v : Nat) (used : Nat)
  /-- The input ends before the representation does. -/
  | needMore
  /-- Section 5.1: the HPACK decoding error. -/
  | decodingError
  deriving DecidableEq, Repr

/-- The input begins with a complete representation. -/
def HasRep (N : PrefixSize) (input : List UInt8) : Prop :=
  ∃ rep v rest, input = rep ++ rest ∧ Represents N rep v

/-- RFC 7541 Section 5.1 and Section 7.4, decoder rule. Given the octets
`input` that start at an integer with prefix size `N`, under limits `L`, the
decoder may report `o` exactly when:

* If the input begins with a complete representation `rep` of value `v`:
  within the limits, the decoder reports that value and `rep`'s length; over
  either limit, Section 5.1 says it "MUST be treated as decoding errors". A
  non-minimal representation within the limits is a valid integer and must
  be accepted.
* If the input ends inside a representation: when some way the
  representation could finish stays within the limits, the decoder reports
  that it needs more octets. When every way it could finish exceeds a limit
  (more octets than `maxOctets` already, or a partial value already above
  `maxValue`, since later groups only add to it), the representation exceeds
  the limits whatever follows, and Section 5.1 requires the decoding error
  now. This is the padded-encoding case ("send a large number of zero
  values ... could be used to overflow integer values") that the octet-length
  limit of Sections 5.1 and 7.4 exists for: a decoder may not keep buffering
  an over-long run of 0x80 octets.

The octets after the representation are not the integer's; the decoder does
not look at them. -/
def DecoderMust (N : PrefixSize) (L : Limits) (input : List UInt8) (o : Outcome) : Prop :=
  (∀ rep v rest, input = rep ++ rest → Represents N rep v →
      (Within L rep v → o = .value v rep.length) ∧
      (¬ Within L rep v → o = .decodingError)) ∧
  (¬ HasRep N input →
      ((∃ ext v, Represents N (input ++ ext) v ∧ Within L (input ++ ext) v) →
          o = .needMore) ∧
      ((∀ ext v, Represents N (input ++ ext) v → ¬ Within L (input ++ ext) v) →
          o = .decodingError))

/-- RFC 9204 Section 4.1.1: "QPACK implementations MUST be able to decode
integers up to and including 62 bits long." A QPACK use of this
representation with prefix size `N` must set limits that admit every value
below 2^62 in its minimal form: the value limit is at least 2^62-1, and the
octet-length limit is at least the length of the RFC 7541 encoder's output for
2^62-1, the longest minimal representation of any such value. -/
def QpackLimits (N : PrefixSize) (L : Limits) : Prop :=
  2 ^ 62 - 1 ≤ L.maxValue ∧ (rfcEncode N 0 (2 ^ 62 - 1)).length ≤ L.maxOctets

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

private theorem contEncodeFuel_props :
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

private theorem firstOctet_bits (N : PrefixSize) (flags p : Nat) (hf : FlagsFit N flags)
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

/-! ## Appendix C.1 examples -/

def N5 : PrefixSize := ⟨5, by decide, by decide⟩
def N8 : PrefixSize := ⟨8, by decide, by decide⟩

/-- C.1.1: 10 with a 5-bit prefix is the single octet 0x0a (the three "X"
bits shown as 0). -/
example : rfcEncode N5 0 10 = [0x0a] := by decide
example : Represents N5 [0x0a] 10 :=
  Represents.inPrefix (N := N5) 0x0a (by decide)

/-- C.1.2: 1337 with a 5-bit prefix is 0x1f 0x9a 0x0a. -/
example : rfcEncode N5 0 1337 = [0x1f, 0x9a, 0x0a] := by decide
example : Represents N5 [0x1f, 0x9a, 0x0a] 1337 := by
  have := Represents.extended (N := N5) 0x1f [0x9a, 0x0a] (by decide) (by decide)
  exact this

/-- C.1.3: 42 at an octet boundary (8-bit prefix) is the single octet 0x2a. -/
example : rfcEncode N8 0 42 = [0x2a] := by decide
example : Represents N8 [0x2a] 42 :=
  Represents.inPrefix (N := N8) 0x2a (by decide)

/-- Section 5.1, "an encoder to send a large number of zero values": a
padded representation of 31 with a 5-bit prefix is valid, and not
minimal. -/
example : Represents N5 [0x1f, 0x80, 0x80, 0x00] 31 := by
  have := Represents.extended (N := N5) 0x1f [0x80, 0x80, 0x00] (by decide) (by decide)
  exact this
example : ¬ IsMinimal [0x1f, 0x80, 0x80, 0x00] := by unfold IsMinimal; decide

/-- Sections 5.1 and 7.4, the padded-encoding attack: with an octet-length
limit of 3, an unfinished run 0x1f 0x80 0x80 0x80 already exceeds the limit
however it ends, so the decoder must report the decoding error, not ask for
more octets. -/
example (o : Outcome) (L : Limits) (hL : L.maxOctets = 3)
    (h : DecoderMust N5 L [0x1f, 0x80, 0x80, 0x80] o) : o = .decodingError := by
  have hn : ¬ HasRep N5 [0x1f, 0x80, 0x80, 0x80] := by
    rintro ⟨rep, v, rest, he, hr⟩
    cases hr with
    | inPrefix b hb =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he; exact absurd hb (by decide)
    | extended b cs hb hc =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      match cs, he, hc with
      | [], _, hc => simp [isContList] at hc
      | [c], he, hc =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, -⟩ := he; exact absurd hc (by decide)
      | [c, d], he, hc =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, -⟩ := he; exact absurd hc (by decide)
      | [c, d, e], he, hc =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl, -⟩ := he; exact absurd hc (by decide)
      | _ :: _ :: _ :: _ :: _, he, _ => simp at he
  refine (h.2 hn).2 ?_
  intro ext v _ hw
  have := hw.2
  simp [hL] at this

/-! ## Interface

The integer codec as the HPACK and QPACK layers use it. Below it is a run of
octets; above it is the representation that holds the integer.

The reader is the Rust `Integer`: built for a prefix size and limits, it takes
one octet at a time until it has decided (`full`), then reports. The writer is
the Rust `PutInteger`: built for a prefix size, the enclosing representation's
flag bits in place above the prefix, and a value, it writes the
representation. The Rust integers are `u64` and `usize`, so the obligations
hold for values and limits up to the bounds the implementation names. -/

namespace Interface

/-- The reader (Rust `Integer`): `start N L` is `Integer::with_limits N
L.maxValue L.maxOctets`, `byte` takes one octet, `full` says the integer or
the error is decided, and `result` is what `next` reports, `needMore` while
nothing is decided. -/
structure Reader (σ : Type) where
  start : PrefixSize → Limits → σ
  byte : σ → UInt8 → σ
  full : σ → Bool
  result : σ → Outcome

/-- The reader fed `input` one octet at a time, stopping once it is full: its
state and the number of octets it took (Rust `Bytewise::run`). -/
def Reader.feed {σ : Type} (r : Reader σ) : σ → List UInt8 → σ × Nat
  | s, [] => (s, 0)
  | s, b :: bs =>
    if r.full s then (s, 0)
    else
      let t := r.feed (r.byte s b) bs
      (t.1, t.2 + 1)

/-- Feeding two runs in turn is feeding their concatenation: the obligations
below, stated for one run, cover input that arrives in pieces. -/
theorem Reader.feed_append {σ : Type} (r : Reader σ) :
    ∀ (s : σ) (a b : List UInt8),
      r.feed s (a ++ b) = ((r.feed (r.feed s a).1 b).1, (r.feed s a).2 + (r.feed (r.feed s a).1 b).2)
  | s, [], b => by simp [Reader.feed]
  | s, x :: a, b => by
    by_cases hf : r.full s = true
    · cases b with
      | nil => simp [Reader.feed, hf]
      | cons y b => simp [Reader.feed, hf]
    · have ih := Reader.feed_append r (r.byte s x) a b
      simp only [List.cons_append, Reader.feed, hf, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [ih]
      simp only [Prod.mk.injEq, true_and]
      omega

/-- RFC 7541 Section 5.1 and Section 7.4, for the reader. For every prefix size
and limits within the implementation's bounds and every input: what the reader
reports after taking octets until it is full is the outcome `DecoderMust`
requires, and it took exactly the octets of the representation it reports.
It is full exactly when it reports something other than `needMore`. -/
structure ReaderObligations {σ : Type} (r : Reader σ) (valueBound octetBound : Nat) : Prop where
  decode : ∀ N L input, L.maxValue ≤ valueBound → L.maxOctets ≤ octetBound →
    DecoderMust N L input (r.result (r.feed (r.start N L) input).1)
  used : ∀ N L input v used, L.maxValue ≤ valueBound → L.maxOctets ≤ octetBound →
    r.result (r.feed (r.start N L) input).1 = .value v used →
    (r.feed (r.start N L) input).2 = used
  full : ∀ N L input, L.maxValue ≤ valueBound → L.maxOctets ≤ octetBound →
    (r.full (r.feed (r.start N L) input).1 = true ↔
      r.result (r.feed (r.start N L) input).1 ≠ .needMore)

/-- The writer (Rust `PutInteger`): `encode N flags v` is `PutInteger::new N
flags v` emitted to the end, or `none` for its `Flags` error; `flags` are the
enclosing representation's bits in place above the prefix. `size N v` is
`PutInteger::size N v`, the length the caller reserves. -/
structure Writer where
  encode : PrefixSize → UInt8 → Nat → Option (List UInt8)
  size : PrefixSize → Nat → Nat

/-- RFC 7541 Section 5.1, for the writer: flag bits that overlap the prefix are
refused; otherwise it writes a representation `EncoderMay` allows for the
value with those flag bits above the prefix, of the length `size` gave. -/
structure WriterObligations (w : Writer) (valueBound : Nat) : Prop where
  flags : ∀ N flags v, flags.toNat % 2 ^ N.n ≠ 0 → w.encode N flags v = none
  encode : ∀ N flags v, flags.toNat % 2 ^ N.n = 0 → v ≤ valueBound →
    ∃ out, w.encode N flags v = some out ∧ EncoderMay N (flags.toNat / 2 ^ N.n) v out
  size : ∀ N flags v out, w.encode N flags v = some out → out.length = w.size N v

private theorem rfcEncode_length (N : PrefixSize) (f g v : Nat) :
    (rfcEncode N f v).length = (rfcEncode N g v).length := by
  unfold rfcEncode
  by_cases hv : v < N.maxPrefix <;> simp [hv]

/-- The RFC's encoding pseudocode, as a writer. -/
def rfcWriter : Writer where
  encode N flags v := if flags.toNat % 2 ^ N.n = 0 then some (rfcEncode N (flags.toNat / 2 ^ N.n) v) else none
  size N v := (rfcEncode N 0 v).length

/-- The writer obligations can be met: the RFC's pseudocode meets them for every
value. -/
theorem rfcWriter_obligations (valueBound : Nat) : WriterObligations rfcWriter valueBound where
  flags N flags v h := by simp [rfcWriter, h]
  encode N flags v h _ := by
    refine ⟨_, by simp [rfcWriter, h], (rfcEncode_allowed N _ v ?_).1⟩
    unfold FlagsFit
    have hf : flags.toNat < 2 ^ 8 := flags.toNat_lt
    have h8 : 2 ^ 8 = 2 ^ N.n * 2 ^ (8 - N.n) := by
      rw [← Nat.pow_add]; congr 1; have := N.le_eight; omega
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← h8]
    exact hf
  size N flags v out h := by
    by_cases hz : flags.toNat % 2 ^ N.n = 0
    · simp only [rfcWriter, hz, ↓reduceIte, Option.some.injEq] at h
      rw [← h]; exact rfcEncode_length N _ 0 v
    · simp [rfcWriter, hz] at h

/-- What an integer codec must prove, for the Rust bounds `valueBound`
(`u64::MAX`) and `octetBound` (`usize::MAX`). -/
structure Obligations {σ : Type} (r : Reader σ) (w : Writer) (valueBound octetBound : Nat) : Prop where
  reader : ReaderObligations r valueBound octetBound
  writer : WriterObligations w valueBound

end Interface

end PrefixInt
