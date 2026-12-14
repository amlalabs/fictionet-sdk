module

public import Huffman.Spec.ProtoSpec

section

@[expose] public section

namespace Fictionet.Spec.Huffman

/-- The contract for a Huffman encoder. RFC 7541 Section 5.2. -/
def HuffmanEncoderCorrect (enc : List Byte → List Byte) : Prop :=
  ∀ s, HuffmanEncodes s (enc s)

/-! ## Integers (RFC 7541 Section 5.1)

The integer representation is the prefix-int spec's (`PrefixIntProtoSpec`);
this section names it for the string literal's String Length and states the
string-literal decoder's contract on it. -/

/-- The value of the continuation octets of an integer, the first octet being
the least significant 7 bits. RFC 7541 Section 5.1: "reversing the order of the
octets in the list. Then, for each octet, its most significant bit is removed.
The remaining bits of the octets are concatenated". -/
abbrev contValue := PrefixInt.contValue

/-- The N-bit prefix of the first octet. RFC 7541 Section 5.1. The `8 - N` bits
above it belong to the representation that contains the integer (for a string
literal, the H flag). -/
def prefixOf (N : Nat) (first : Byte) : Nat := first.toNat % 2 ^ N

/-- A prefix size the RFC defines. RFC 7541 Section 5.1: "The prefix size, N,
is always between 1 and 8 bits." No other N gives an integer format. -/
abbrev PrefixSize (N : Nat) : Prop := PrefixInt.PrefixSize.Valid N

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

/-- `first :: cont` represents the integer `v` with an N-bit prefix: the
prefix-int representation (`PrefixInt.Represents`, RFC 7541 Section 5.1,
Figures 2 and 3). N must be a prefix size the RFC defines (`PrefixSize`); for
any other N nothing is a representation. Redundant high-order zero groups (for
example `0x80 0x00`) are part of the format: the RFC notes "It is also
possible for an encoder to send a large number of zero values", and only
limits them through implementation limits. -/
def IntRep (N v : Nat) (first : Byte) (cont : List Byte) : Prop :=
  PrefixInt.RepresentsAt N (first :: cont) v

instance (N v : Nat) (first : Byte) (cont : List Byte) : Decidable (IntRep N v first cont) :=
  inferInstanceAs (Decidable (PrefixInt.RepresentsAt N (first :: cont) v))

/-- Implementation limits on an integer, chosen by the implementation: the
prefix-int limits (RFC 7541 Section 5.1: "Integer encodings that exceed
implementation limits -- in value or octet length -- MUST be treated as
decoding errors. Different limits can be set for each of the different uses of
integers"). `maxOctets` counts the prefix octet. -/
abbrev IntLimits := PrefixInt.Limits

/- RFC 7541 §5.1, verbatim:

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

/-- Integer decoding errors. -/
inductive IntError where
  /-- The input ends before the integer does (no octet, or no final octet with
  the most significant bit 0). RFC 7541 Section 5.1. -/
  | incomplete
  /-- The integer exceeds the implementation's limits, in value or in octet
  length. RFC 7541 Section 5.1, "MUST be treated as decoding errors". -/
  | exceedsLimit
  deriving DecidableEq, Repr

/-- `first :: cont` is the start of an integer representation, complete or
not: a prefix below 2^N - 1 with nothing after it, or a full prefix followed by
continuation octets of which all but possibly the last have the top bit set. -/
def IntStart (N : Nat) (first : Byte) (cont : List Byte) : Prop :=
  if prefixOf N first < 2 ^ N - 1 then cont = []
  else ∀ b ∈ cont.dropLast, 128 ≤ b.toNat

/-- The value read so far from `first :: cont`. Later octets only add to it, so
it is a lower bound on the final value. -/
def startValue (N : Nat) (first : Byte) (cont : List Byte) : Nat :=
  if prefixOf N first < 2 ^ N - 1 then prefixOf N first
  else 2 ^ N - 1 + contValue cont

/-- When each integer decoding error applies to the input `bytes`. RFC 7541
Section 5.1. -/
def IntErrorApplies (lim : IntLimits) (N : Nat) (bytes : List Byte) : IntError → Prop
  | .incomplete =>
      ¬ ∃ v first cont rest, bytes = first :: (cont ++ rest) ∧ IntRep N v first cont
  | .exceedsLimit =>
      ∃ first cont rest, bytes = first :: (cont ++ rest) ∧ IntStart N first cont ∧
        (lim.maxOctets < 1 + cont.length ∨ lim.maxValue < startValue N first cont)

/-- The contract for an integer decoder with prefix size N and limits `lim`. It
returns the value and the input after the integer. It must accept exactly the
inputs that start with a representation within the limits, and reject the rest
with an error that applies. N must be a prefix size the RFC defines
(`PrefixSize`), so no decoder meets this contract for any other N. RFC 7541
Section 5.1. -/
def IntDecoderCorrect (lim : IntLimits) (N : Nat)
    (dec : List Byte → Except IntError (Nat × List Byte)) : Prop :=
  PrefixSize N ∧
  ∀ bytes,
    (∀ v rest, dec bytes = .ok (v, rest) ↔
      ∃ first cont, bytes = first :: (cont ++ rest) ∧ IntRep N v first cont ∧
        PrefixInt.Within lim (first :: cont) v) ∧
    (∀ e, dec bytes = .error e → IntErrorApplies lim N bytes e)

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

/-- What an integer encoder may produce for `v`, given the `8 - N` high bits
`high` of the first octet that belong to the enclosing representation: any
representation of `v` that keeps those high bits, as the prefix-int encoder
rule allows (`PrefixInt.EncoderMay`). RFC 7541 Section 5.1. -/
def IntEncodes (N v high : Nat) (out : List Byte) : Prop :=
  PrefixInt.EncoderMayAt N high v out

/-- The representation the pseudocode of RFC 7541 Section 5.1 produces: no
redundant zero groups (`PrefixInt.IsMinimal`). -/
def IntRepMinimal (N v : Nat) (first : Byte) (cont : List Byte) : Prop :=
  IntRep N v first cont ∧ PrefixInt.IsMinimal (first :: cont)

/-- The contract for an integer encoder. N must be a prefix size the RFC
defines (`PrefixSize`). RFC 7541 Section 5.1. -/
def IntEncoderCorrect (N : Nat) (enc : Nat → Nat → List Byte) : Prop :=
  PrefixSize N ∧ ∀ v high, high < 2 ^ (8 - N) → IntEncodes N v high (enc v high)

/-! ## String literals (RFC 7541 Section 5.2) -/

/-- The H flag: the most significant bit of the first octet. RFC 7541
Section 5.2, Figure 4: "H: A one-bit flag, H, indicating whether or not the
octets of the string are Huffman encoded." -/
def hFlag (first : Byte) : Bool := 128 ≤ first.toNat

/- RFC 7541 §5.2, verbatim:

   Header field names and header field values can be represented as
   string literals.  A string literal is encoded as a sequence of
   octets, either by directly encoding the string literal's octets or by
   using a Huffman code (see [HUFFMAN]).

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | H |    String Length (7+)     |
   +---+---------------------------+
   |  String Data (Length octets)  |
   +-------------------------------+

                  Figure 4: String Literal Representation

   A string literal representation contains the following fields:

   H: A one-bit flag, H, indicating whether or not the octets of the
      string are Huffman encoded.

   String Length:  The number of octets used to encode the string
      literal, encoded as an integer with a 7-bit prefix (see
      Section 5.1).

   String Data:  The encoded data of the string literal.  If H is '0',
      then the encoded data is the raw octets of the string literal.  If
      H is '1', then the encoded data is the Huffman encoding of the
      string literal.
-/

/-- `first :: cont ++ data` is a string literal whose decoded value is `v`.
RFC 7541 Section 5.2: String Length is "The number of octets used to encode
the string literal, encoded as an integer with a 7-bit prefix"; the String Data
is that many octets; "If H is '0', then the encoded data is the raw octets of
the string literal. If H is '1', then the encoded data is the Huffman encoding
of the string literal." -/
def StringRep (v : List Byte) (first : Byte) (cont data : List Byte) : Prop :=
  IntRep 7 data.length first cont ∧
  (if hFlag first then HuffmanDecodesTo data v else data = v)

/- RFC 7541 §7.4, verbatim:

   An implementation has to set a limit for the values it accepts for
   integers, as well as for the encoded length (see Section 5.1).  In
   the same way, it has to set a limit to the length it accepts for
   string literals (see Section 5.2).
-/

/-- String literal decoding errors. -/
inductive StringError where
  /-- The String Length field is incomplete or over the limits. RFC 7541
  Sections 5.1 and 5.2. -/
  | length (e : IntError)
  /-- Fewer than String Length octets follow. RFC 7541 Section 5.2, Figure 4:
  "String Data (Length octets)". -/
  | incomplete
  /-- The Huffman-encoded data is invalid. RFC 7541 Section 5.2. -/
  | huffman (e : HuffmanError)
  deriving DecidableEq, Repr

/-- When each string literal decoding error applies to the input `bytes`,
with limits `lim` on the String Length integer. RFC 7541 Sections 5.1 and
5.2. -/
def StringErrorApplies (lim : IntLimits) (bytes : List Byte) : StringError → Prop
  | .length e => IntErrorApplies lim 7 bytes e
  | .incomplete =>
      ∃ n first cont rest, bytes = first :: (cont ++ rest) ∧ IntRep 7 n first cont ∧
        PrefixInt.Within lim (first :: cont) n ∧ rest.length < n
  | .huffman e =>
      ∃ first cont data rest, bytes = first :: (cont ++ data ++ rest) ∧
        IntRep 7 data.length first cont ∧ PrefixInt.Within lim (first :: cont) data.length ∧
        hFlag first = true ∧ HuffmanErrorApplies data e

/-- The contract for a string literal decoder with limits `lim` on String
Length. It returns the decoded octets and the input after the literal. It must
accept exactly the inputs that start with a valid string literal within the
limits, and reject the rest with an error that applies. RFC 7541 Section 5.2. -/
def StringDecoderCorrect (lim : IntLimits)
    (dec : List Byte → Except StringError (List Byte × List Byte)) : Prop :=
  ∀ bytes,
    (∀ v rest, dec bytes = .ok (v, rest) ↔
      ∃ first cont data, bytes = first :: (cont ++ data ++ rest) ∧
        StringRep v first cont data ∧ PrefixInt.Within lim (first :: cont) data.length) ∧
    (∀ e, dec bytes = .error e → StringErrorApplies lim bytes e)

/-- What a string literal encoder may produce for `v`: a string literal whose
value is `v`, raw or Huffman-encoded (the RFC leaves the choice to the
encoder). With H = 1 the data is fixed: see `huffmanDecodesTo_iff_encodes`.
RFC 7541 Section 5.2. -/
def StringEncodes (v out : List Byte) : Prop :=
  ∃ first cont data, out = first :: (cont ++ data) ∧ StringRep v first cont data

/-- The contract for a string literal encoder; `huff` is the encoder's choice
of the H flag. RFC 7541 Section 5.2. -/
def StringEncoderCorrect (enc : Bool → List Byte → List Byte) : Prop :=
  ∀ huff v, StringEncodes v (enc huff v) ∧
    ∃ first rest, enc huff v = first :: rest ∧ hFlag first = huff

/-! ## Reference functions

Executable versions of the rules above, with one fixed order of errors. They
are used to check the spec against the RFC's examples; implementations are
judged against the contracts, not against these. -/

/-- The symbol whose code is exactly `acc`, if any. -/
def matchCode (acc : Bits) : Option Sym :=
  (List.finRange 257).find? (fun s => code s == (bitsVal acc, acc.length))

/-- Read a bit string as whole codes, returning the symbols and the
incomplete code left at the end. -/
def segment (bits : Bits) : List Sym × Bits :=
  go [] bits []
where
  go (acc : Bits) : Bits → List Sym → List Sym × Bits
    | [], out => (out.reverse, acc)
    | b :: bs, out =>
        match matchCode (acc ++ [b]) with
        | some s => go [] bs (s :: out)
        | none => go (acc ++ [b]) bs out

/-- Reference Huffman decoder. -/
def decodeHuffman (data : List Byte) : Except HuffmanError (List Byte) :=
  let (ss, pad) := segment (octetsBits data)
  if ss.contains eos then .error .eosSymbol
  else if 7 < pad.length then .error .paddingTooLong
  else if !pad.isPrefixOf (symBits eos) then .error .paddingNotEos
  else .ok (ss.map (fun s => UInt8.ofNat s.val))

/-- The integer errors of what the continuation reader reports: input that ends
first is `incomplete`, a value or octet count past a limit is
`exceedsLimit`. -/
def ofContRead : PrefixInt.ContRead → Except IntError (Nat × List Byte)
  | .value v rest => .ok (v, rest)
  | .needMore => .error .incomplete
  | .decodingError => .error .exceedsLimit

/-- Reference integer decoder, following the pseudocode of RFC 7541
Section 5.1. The continuation octets are read by the prefix-int reference
reader (`PrefixInt.readCont`), counting the prefix octet. -/
def decodeInt (lim : IntLimits) (N : Nat) (bytes : List Byte) :
    Except IntError (Nat × List Byte) :=
  match bytes with
  | [] => .error .incomplete
  | first :: rest =>
      let p := prefixOf N first
      if p < 2 ^ N - 1 then
        if lim.maxValue < p || lim.maxOctets < 1 then .error .exceedsLimit
        else .ok (p, rest)
      else ofContRead (PrefixInt.readCont lim p 0 1 rest)

/-- Reference integer encoder, the pseudocode of RFC 7541 Section 5.1, with the
continuation octets written by the prefix-int encoder (`PrefixInt.contEncode`). -/
def encodeInt (N v high : Nat) : List Byte :=
  if v < 2 ^ N - 1 then [UInt8.ofNat (high * 2 ^ N + v)]
  else UInt8.ofNat (high * 2 ^ N + (2 ^ N - 1)) :: PrefixInt.contEncode (v - (2 ^ N - 1))

/-- Reference string literal decoder. -/
def decodeString (lim : IntLimits) (bytes : List Byte) :
    Except StringError (List Byte × List Byte) :=
  match bytes with
  | [] => .error (.length .incomplete)
  | first :: _ =>
      match decodeInt lim 7 bytes with
      | .error e => .error (.length e)
      | .ok (n, rest) =>
          if rest.length < n then .error .incomplete
          else
            let data := rest.take n
            if hFlag first then
              match decodeHuffman data with
              | .ok v => .ok (v, rest.drop n)
              | .error e => .error (.huffman e)
            else .ok (data, rest.drop n)

/-- Reference string literal encoder. -/
def encodeString (huff : Bool) (v : List Byte) : List Byte :=
  if huff then
    let d := encodeHuffman v
    encodeInt 7 d.length 1 ++ d
  else encodeInt 7 v.length 0 ++ v

/-! ## The RFC's examples

RFC 7541 Appendix C.1 (integers), C.4.1 to C.4.3 and C.6.1 (Huffman-encoded
string literals). -/

/-- Octets from a string, one octet per character (the examples are ASCII). -/
def ascii (s : String) : List Byte := s.toList.map (fun c => UInt8.ofNat c.toNat)

end Fictionet.Spec.Huffman

end
