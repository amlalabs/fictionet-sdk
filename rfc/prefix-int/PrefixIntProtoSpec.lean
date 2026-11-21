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

/- RFC 7541 §5.1, verbatim:

   Integers are used to represent name indexes, header field indexes, or
   string lengths.  An integer representation can start anywhere within
   an octet.  To allow for optimized processing, an integer
   representation always finishes at the end of an octet.

   An integer is represented in two parts: a prefix that fills the
   current octet and an optional list of octets that are used if the
   integer value does not fit within the prefix.  The number of bits of
   the prefix (called N) is a parameter of the integer representation.

   If the integer value is small enough, i.e., strictly less than 2^N-1,
   it is encoded within the N-bit prefix.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | ? | ? | ? |       Value       |
   +---+---+---+-------------------+

    Figure 2: Integer Value Encoded within the Prefix (Shown for N = 5)

   Otherwise, all the bits of the prefix are set to 1, and the value,
   decreased by 2^N-1, is encoded using a list of one or more octets.
   The most significant bit of each octet is used as a continuation
   flag: its value is set to 1 except for the last octet in the list.
   The remaining bits of the octets are used to encode the decreased
   value.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | ? | ? | ? | 1   1   1   1   1 |
   +---+---+---+-------------------+
   | 1 |    Value-(2^N-1) LSB      |
   +---+---------------------------+
                  ...
   +---+---------------------------+
   | 0 |    Value-(2^N-1) MSB      |
   +---+---------------------------+

    Figure 3: Integer Value Encoded after the Prefix (Shown for N = 5)

   Decoding the integer value from the list of octets starts by
   reversing the order of the octets in the list.  Then, for each octet,
   its most significant bit is removed.  The remaining bits of the
   octets are concatenated, and the resulting value is increased by
   2^N-1 to obtain the integer value.

   The prefix size, N, is always between 1 and 8 bits.  An integer
   starting at an octet boundary will have an 8-bit prefix.

   Pseudocode to represent an integer I is as follows:

   if I < 2^N - 1, encode I on N bits
   else
       encode (2^N - 1) on N bits
       I = I - (2^N - 1)
       while I >= 128
            encode (I % 128 + 128) on 8 bits
            I = I / 128
       encode I on 8 bits
   Pseudocode to decode an integer I is as follows:

   decode I from the next N bits
   if I < 2^N - 1, return I
   else
       M = 0
       repeat
           B = next octet
           I = I + (B & 127) * 2^M
           M = M + 7
       while B & 128 == 128
       return I

   Examples illustrating the encoding of integers are available in
   Appendix C.1.

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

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

/- RFC 7541 §5.1, verbatim:

   If the integer value is small enough, i.e., strictly less than 2^N-1,
   it is encoded within the N-bit prefix.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | ? | ? | ? |       Value       |
   +---+---+---+-------------------+

    Figure 2: Integer Value Encoded within the Prefix (Shown for N = 5)

   Otherwise, all the bits of the prefix are set to 1, and the value,
   decreased by 2^N-1, is encoded using a list of one or more octets.
   The most significant bit of each octet is used as a continuation
   flag: its value is set to 1 except for the last octet in the list.
   The remaining bits of the octets are used to encode the decreased
   value.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | ? | ? | ? | 1   1   1   1   1 |
   +---+---+---+-------------------+
   | 1 |    Value-(2^N-1) LSB      |
   +---+---------------------------+
                  ...
   +---+---------------------------+
   | 0 |    Value-(2^N-1) MSB      |
   +---+---------------------------+

    Figure 3: Integer Value Encoded after the Prefix (Shown for N = 5)

   Decoding the integer value from the list of octets starts by
   reversing the order of the octets in the list.  Then, for each octet,
   its most significant bit is removed.  The remaining bits of the
   octets are concatenated, and the resulting value is increased by
   2^N-1 to obtain the integer value.

   The prefix size, N, is always between 1 and 8 bits.  An integer
   starting at an octet boundary will have an 8-bit prefix.

   Pseudocode to represent an integer I is as follows:

   if I < 2^N - 1, encode I on N bits
   else
       encode (2^N - 1) on N bits
       I = I - (2^N - 1)
       while I >= 128
            encode (I % 128 + 128) on 8 bits
            I = I / 128
       encode I on 8 bits
   Pseudocode to decode an integer I is as follows:
-/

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

/- RFC 7541 §5.1, verbatim:

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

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

/- RFC 7541 §5.1, verbatim:

   Integers are used to represent name indexes, header field indexes, or
   string lengths.  An integer representation can start anywhere within
   an octet.  To allow for optimized processing, an integer
   representation always finishes at the end of an octet.

   An integer is represented in two parts: a prefix that fills the
   current octet and an optional list of octets that are used if the
   integer value does not fit within the prefix.  The number of bits of
   the prefix (called N) is a parameter of the integer representation.

   If the integer value is small enough, i.e., strictly less than 2^N-1,
   it is encoded within the N-bit prefix.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | ? | ? | ? |       Value       |
   +---+---+---+-------------------+

    Figure 2: Integer Value Encoded within the Prefix (Shown for N = 5)

   Otherwise, all the bits of the prefix are set to 1, and the value,
   decreased by 2^N-1, is encoded using a list of one or more octets.
   The most significant bit of each octet is used as a continuation
   flag: its value is set to 1 except for the last octet in the list.
   The remaining bits of the octets are used to encode the decreased
   value.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | ? | ? | ? | 1   1   1   1   1 |
   +---+---+---+-------------------+
   | 1 |    Value-(2^N-1) LSB      |
   +---+---------------------------+
                  ...
   +---+---------------------------+
   | 0 |    Value-(2^N-1) MSB      |
   +---+---------------------------+

    Figure 3: Integer Value Encoded after the Prefix (Shown for N = 5)

   Decoding the integer value from the list of octets starts by
   reversing the order of the octets in the list.  Then, for each octet,
   its most significant bit is removed.  The remaining bits of the
   octets are concatenated, and the resulting value is increased by
   2^N-1 to obtain the integer value.

   The prefix size, N, is always between 1 and 8 bits.  An integer
   starting at an octet boundary will have an 8-bit prefix.

   Pseudocode to represent an integer I is as follows:

   if I < 2^N - 1, encode I on N bits
   else
       encode (2^N - 1) on N bits
       I = I - (2^N - 1)
       while I >= 128
            encode (I % 128 + 128) on 8 bits
            I = I / 128
       encode I on 8 bits
   Pseudocode to decode an integer I is as follows:

   decode I from the next N bits
   if I < 2^N - 1, return I
   else
       M = 0
       repeat
           B = next octet
           I = I + (B & 127) * 2^M
           M = M + 7
       while B & 128 == 128
       return I

   Examples illustrating the encoding of integers are available in
   Appendix C.1.

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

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

/- RFC 7541 §5.1, verbatim:

   Pseudocode to represent an integer I is as follows:

   if I < 2^N - 1, encode I on N bits
   else
       encode (2^N - 1) on N bits
       I = I - (2^N - 1)
       while I >= 128
            encode (I % 128 + 128) on 8 bits
            I = I / 128
       encode I on 8 bits
   Pseudocode to decode an integer I is as follows:
-/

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

/- RFC 7541 §5.1, verbatim:

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/
/- RFC 7541 §7.4, verbatim:

   An implementation has to set a limit for the values it accepts for
   integers, as well as for the encoded length (see Section 5.1).  In
   the same way, it has to set a limit to the length it accepts for
   string literals (see Section 5.2).
-/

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

/- RFC 7541 §5.1, verbatim:

   if I < 2^N - 1, encode I on N bits
   else
       encode (2^N - 1) on N bits
       I = I - (2^N - 1)
       while I >= 128
            encode (I % 128 + 128) on 8 bits
            I = I / 128
       encode I on 8 bits
   Pseudocode to decode an integer I is as follows:

   decode I from the next N bits
   if I < 2^N - 1, return I
   else
       M = 0
       repeat
           B = next octet
           I = I + (B & 127) * 2^M
           M = M + 7
       while B & 128 == 128
       return I

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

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

/-! ## Deciding the rules

`Represents` and `EncoderMay` are decidable: a representation is a first
octet and a list of continuation octets, and each case of Section 5.1 is a
finite check on them. -/

/-- RFC 7541 Section 5.1, Figures 2 and 3, case by case on the octets. -/
def RepresentsShape (N : PrefixSize) : List UInt8 → Nat → Prop
  | [], _ => False
  | b :: cs, v =>
    if prefixBits N b < N.maxPrefix then cs = [] ∧ v = prefixBits N b
    else prefixBits N b = N.maxPrefix ∧ isContList cs = true ∧ v = N.maxPrefix + contValue cs

instance decRepresentsShape (N : PrefixSize) : (rep : List UInt8) → (v : Nat) →
    Decidable (RepresentsShape N rep v)
  | [], _ => isFalse id
  | b :: cs, v => inferInstanceAs (Decidable (if prefixBits N b < N.maxPrefix then
      cs = [] ∧ v = prefixBits N b
      else prefixBits N b = N.maxPrefix ∧ isContList cs = true ∧ v = N.maxPrefix + contValue cs))

theorem prefixBits_le (N : PrefixSize) (b : UInt8) : prefixBits N b ≤ N.maxPrefix := by
  have := Nat.mod_lt b.toNat (Nat.two_pow_pos N.n)
  unfold prefixBits PrefixSize.maxPrefix
  omega

theorem represents_iff_shape (N : PrefixSize) (rep : List UInt8) (v : Nat) :
    Represents N rep v ↔ RepresentsShape N rep v := by
  constructor
  · intro h
    cases h with
    | inPrefix b hb => simp [RepresentsShape, hb]
    | extended b cs hb hc =>
      change (if prefixBits N b < N.maxPrefix then
        cs = [] ∧ N.maxPrefix + contValue cs = prefixBits N b
        else prefixBits N b = N.maxPrefix ∧ isContList cs = true ∧
          N.maxPrefix + contValue cs = N.maxPrefix + contValue cs)
      split
      · omega
      · exact ⟨hb, hc, rfl⟩
  · intro h
    cases rep with
    | nil => exact h.elim
    | cons b cs =>
      simp only [RepresentsShape] at h
      split at h
      · rename_i hb
        obtain ⟨rfl, rfl⟩ := h
        exact .inPrefix b hb
      · obtain ⟨hb, hc, rfl⟩ := h
        exact .extended b cs hb hc

instance decRepresents (N : PrefixSize) (rep : List UInt8) (v : Nat) :
    Decidable (Represents N rep v) :=
  decidable_of_iff _ (represents_iff_shape N rep v).symm

theorem encoderMay_cons_iff (N : PrefixSize) (flags v : Nat) (b : UInt8) (rest : List UInt8) :
    EncoderMay N flags v (b :: rest) ↔ Represents N (b :: rest) v ∧ flagBits N b = flags := by
  constructor
  · rintro ⟨hr, b', rest', he, hf⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hr, hf⟩
  · rintro ⟨hr, hf⟩
    exact ⟨hr, b, rest, rfl, hf⟩

instance decEncoderMay (N : PrefixSize) (flags v : Nat) : (out : List UInt8) →
    Decidable (EncoderMay N flags v out)
  | [] => isFalse fun ⟨_, _, _, he, _⟩ => List.cons_ne_nil _ _ he.symm
  | b :: rest => decidable_of_iff _ (encoderMay_cons_iff N flags v b rest).symm

/-! ## The prefix size as a number

The HPACK and QPACK representations name the prefix size of each integer as
a number (7 for an indexed field, 5 for a size update, and so on). These
forms take that number and hold only when it is a prefix size (Section 5.1:
"always between 1 and 8 bits"). -/

/-- RFC 7541 Section 5.1: `n` is a prefix size. -/
def PrefixSize.Valid (n : Nat) : Prop := 1 ≤ n ∧ n ≤ 8

instance (n : Nat) : Decidable (PrefixSize.Valid n) :=
  inferInstanceAs (Decidable (1 ≤ n ∧ n ≤ 8))

/-- The prefix size a valid number names. -/
def PrefixSize.ofValid {n : Nat} (h : PrefixSize.Valid n) : PrefixSize := ⟨n, h.1, h.2⟩

/-- `Represents` with the prefix size given as a number. -/
def RepresentsAt (n : Nat) (rep : List UInt8) (v : Nat) : Prop :=
  ∃ h : PrefixSize.Valid n, Represents (PrefixSize.ofValid h) rep v

instance (n : Nat) (rep : List UInt8) (v : Nat) : Decidable (RepresentsAt n rep v) :=
  if h : PrefixSize.Valid n then
    decidable_of_iff (Represents (PrefixSize.ofValid h) rep v) ⟨fun r => ⟨h, r⟩, fun ⟨_, r⟩ => r⟩
  else isFalse fun ⟨h', _⟩ => h h'

/-- `EncoderMay` with the prefix size given as a number. -/
def EncoderMayAt (n flags v : Nat) (out : List UInt8) : Prop :=
  ∃ h : PrefixSize.Valid n, EncoderMay (PrefixSize.ofValid h) flags v out

instance (n flags v : Nat) (out : List UInt8) : Decidable (EncoderMayAt n flags v out) :=
  if h : PrefixSize.Valid n then
    decidable_of_iff (EncoderMay (PrefixSize.ofValid h) flags v out)
      ⟨fun r => ⟨h, r⟩, fun ⟨_, r⟩ => r⟩
  else isFalse fun ⟨h', _⟩ => h h'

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

/-! ## The reference continuation reader

RFC 7541 Section 5.1 decoding pseudocode, the continuation part:
```
repeat
  B = next octet
  I = I + (B & 127) * 2^M
  M = M + 7
while B & 128 == 128
```
with an implementation's limits checked after each octet. Both a value past
`maxValue` and an octet count past `maxOctets` stop it at once with the
decoding error, since later octets can only keep or raise both. Input that
ends before the final octet stops it with `needMore`.

This is the reference reader of the HPACK, QPACK and string-literal specs.
They differ only in where they start the octet count (the string-literal
reader counts the prefix octet, QPACK counts continuation octets only) and in
the names of their errors. -/

/-- What the continuation reader reports. -/
inductive ContRead where
  /-- The integer's value and the octets after it. -/
  | value (v : Nat) (rest : List UInt8)
  /-- The input ended before the final continuation octet. -/
  | needMore
  /-- The value or the octet count went past a limit. -/
  | decodingError
  deriving DecidableEq, Repr

/-- The continuation reader with accumulated value `acc`, shift `m`, and
`count` octets counted so far, under limits `L`. -/
def readCont (L : Limits) (acc m count : Nat) : List UInt8 → ContRead
  | [] => .needMore
  | b :: bs =>
    let count := count + 1
    let acc := acc + contBits b * 2 ^ m
    if L.maxOctets < count ∨ L.maxValue < acc then .decodingError
    else if contFlag b then readCont L acc (m + 7) count bs
    else .value acc bs

theorem readCont_cons (L : Limits) (acc m count : Nat) (b : UInt8) (bs : List UInt8) :
    readCont L acc m count (b :: bs) =
      if L.maxOctets < count + 1 ∨ L.maxValue < acc + contBits b * 2 ^ m then .decodingError
      else if contFlag b then readCont L (acc + contBits b * 2 ^ m) (m + 7) (count + 1) bs
      else .value (acc + contBits b * 2 ^ m) bs := rfl

private theorem shift_split (acc c w m : Nat) :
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

end PrefixInt
