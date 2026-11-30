module



section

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
a continuation flag". -/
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

/-! ## Appendix C.1 examples -/

def N5 : PrefixSize := ⟨5, by decide, by decide⟩
def N8 : PrefixSize := ⟨8, by decide, by decide⟩

end PrefixInt

end
