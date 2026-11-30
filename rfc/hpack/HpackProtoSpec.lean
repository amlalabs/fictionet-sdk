module

public import Huffman.Facts.ProtoSpec

@[expose] public section

/-!
# HPACK (RFC 7541): the wire format and its rules

## MUST and MUST NOT coverage
State and processing rules, including the RFC checks, live in
`HpackDecodeSpec`; the table below names them.

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 7541 §2.1 | Encode representations in original field order. | `EncoderAllowed` |
| 7541 §2.1 | Decode fields in representation order. | `run`, `Decodes` |
| 7541 §2.3.2 | Duplicate dynamic entries are accepted. | `insertEntry`, `step`, `DecoderAllowed` |
| 7541 §2.3.3 | Reject indexes beyond both tables. | `lookup`, `step`, `DecoderAllowed` |
| 7541 §3.2 | Process representations in order; indexed fields append the referenced field. | `step`, `run` |
| 7541 §3.2 | Literal fields append the field; incremental indexing also inserts it at the front and evicts as needed. | `step`, `insertEntry`, `evictTo`, `run` |
| 7541 §4.2 | The chosen capacity does not exceed the protocol maximum. | `step`, `EncoderAllowed` |
| 7541 §4.2 | A changed capacity is signaled at the start of the next block. | `UpdatesFirst`, `PendingMet`, `EncoderAllowed` |
| 7541 §4.2 | The smallest intervening maximum is signaled before the final maximum, in at most two size updates. | `Ctx.setLimit`, `PendingMet`, `EncoderAllowed` |
| 7541 §5.1 | Reject integers beyond the value limit. | `Limits.policy`, `IntIn`, `DecoderAllowed` |
| 7541 §5.1 | Reject integers beyond the encoded length limit. | `Limits.policy`, `IntIn`, `DecoderAllowed` |
| 7541 §5.2 | Reject Huffman padding longer than seven bits. | `HuffDecodes`, `StrWire`, `DecoderAllowed` |
| 7541 §5.2 | Reject padding that is not an EOS prefix. | `HuffDecodes`, `StrWire`, `DecoderAllowed` |
| 7541 §5.2 | Reject EOS in string data. | `Fictionet.Spec.Huffman.huffBits`, `HuffDecodes`, `DecoderAllowed` |
| 7541 §6.1 | Index zero is a decoding error. | `RepWire`, `lookup`, `step`, `DecoderAllowed` |
| 7541 §6.2.3 | Preserve the never-indexed representation when forwarding. | `Decoded.neverIndexed`, `EncoderAllowed` |
| 7541 §7.1.3 | A field received as never-indexed is always re-encoded as never-indexed; an intermediary never changes that representation. | `EncoderAllowed` |
| 7541 §6.3 | An update stays within the protocol limit; exceeding it is a decoding error. | `step`, `DecoderAllowed` |

This file states RFC 7541 in Lean, written from the RFC text alone. It imports no
implementation. It says:

* which octet strings are header blocks, and what each one decodes to
  (the header list, and the dynamic table after it);
* which octet strings a decoder must reject with a decoding error;
* what an encoder may produce for a header list.

Where the RFC leaves a choice (integer padding, Huffman or raw strings,
indexed or literal names, which literal form, dynamic table sizes, how a
decoder treats a misplaced size update), the spec states the whole set of
allowed choices rather than one answer.

## Sections covered

* §1.3 terms; §2.1 ordering; §2.2 contexts; §2.3 static and dynamic tables
  and the index address space; §2.4 the representations.
* §3.1, §3.2 header block processing.
* §4.1 entry size; §4.2 maximum table size and when size updates must be
  sent; §4.3, §4.4 eviction.
* §5.1 integers, including implementation limits on value and octet length;
  §5.2 string literals, Huffman padding and EOS rules.
* §6.1, §6.2.1, §6.2.2, §6.2.3, §6.3 every representation's bit layout.
* §7.1.3 and §6.2.3 the never-indexed forwarding rule; §7.4 limits.
* Appendix A, the static table (61 entries). Appendix B, the Huffman code, is
  imported from the Huffman spec (`Fictionet.Spec.Huffman.codeTable`).

## Left out, with reasons

* §7.1, §7.1.1, §7.1.2, §7.2, §7.3: security advice to encoders on which
  fields to index. These are choices, not wire rules; the encoder relation
  allows every choice, and the never-indexed MUSTs (§6.2.3, §7.1.3) are in.
* Header list size limits (SETTINGS_MAX_HEADER_LIST_SIZE) and field name and
  value validity (lowercase names, no CR/LF): these are HTTP/2 rules
  (RFC 9113 §6.5.2, §8.2). HPACK treats names and values as opaque octets
  (§1.3), so this spec accepts any octets, including empty names.
Appendix C worked examples are checked in `HpackDecodeSpec`.

## One error

RFC 7541 has exactly one error class, the "decoding error" (§2.3.3, §5.1,
§5.2, §6.1, §6.3).

## What the protocol using HPACK adds

RFC 7541 leaves two things to the protocol that uses it: the maximum table
size it allows (§4.2, §6.3; `Ctx.limit`, changed by `Ctx.setLimit`) and what
a decoding error does to the connection. It also gives the decoder no rule
for a block that breaks the encoder's §4.2 rules (a size update after a
field, or a missing one after a reduction). Those rules belong to the
protocol; for HTTP/2 they are RFC 9113 §4.3 and §4.3.1, stated in
`rfc/http2`.
-/

namespace Hpack

/-- An octet string. Names and values are opaque octet sequences (§1.3). -/
abbrev Bytes := List UInt8

/-- Octets of an ASCII string; used only to write down Appendix A. -/
abbrev ascii := Fictionet.Spec.Huffman.ascii

/-! ## §1.3 Header fields -/

/- RFC 7541 §1.3, verbatim:

   Header Field:  A name-value pair.  Both the name and value are
      treated as opaque sequences of octets.

   Header List:  A header list is an ordered collection of header fields
      that are encoded jointly and can contain duplicate header fields.
      A complete list of header fields contained in an HTTP/2 header
      block is a header list.
-/

/-- A header field: a name-value pair, both opaque octet sequences (§1.3). -/
structure Field where
  name : Bytes
  value : Bytes
  deriving DecidableEq, Repr

/-! ## Appendix A: the static table -/

/- RFC 7541 §2.3.1, verbatim:

   The static table consists of a predefined static list of header
   fields.  Its entries are defined in Appendix A.
-/
/- RFC 7541 Appendix A, verbatim:

   The static table (see Section 2.3.1) consists in a predefined and
   unchangeable list of header fields.

   The static table was created from the most frequent header fields
   used by popular web sites, with the addition of HTTP/2-specific
   pseudo-header fields (see Section 8.1.2.1 of [HTTP2]).  For header
   fields with a few frequent values, an entry was added for each of
   these frequent values.  For other header fields, an entry was added
   with an empty value.

   Table 1 lists the predefined header fields that make up the static
   table and gives the index of each entry.

          +-------+-----------------------------+---------------+
          | Index | Header Name                 | Header Value  |
          +-------+-----------------------------+---------------+
          | 1     | :authority                  |               |
          | 2     | :method                     | GET           |
          | 3     | :method                     | POST          |
          | 4     | :path                       | /             |
          | 5     | :path                       | /index.html   |
          | 6     | :scheme                     | http          |
          | 7     | :scheme                     | https         |
          | 8     | :status                     | 200           |
          | 9     | :status                     | 204           |
          | 10    | :status                     | 206           |
          | 11    | :status                     | 304           |
          | 12    | :status                     | 400           |
          | 13    | :status                     | 404           |
          | 14    | :status                     | 500           |
          | 15    | accept-charset              |               |
          | 16    | accept-encoding             | gzip, deflate |
          | 17    | accept-language             |               |
          | 18    | accept-ranges               |               |
          | 19    | accept                      |               |
          | 20    | access-control-allow-origin |               |
          | 21    | age                         |               |
          | 22    | allow                       |               |
          | 23    | authorization               |               |
          | 24    | cache-control               |               |
          | 25    | content-disposition         |               |
          | 26    | content-encoding            |               |
          | 27    | content-language            |               |
          | 28    | content-length              |               |
          | 29    | content-location            |               |
          | 30    | content-range               |               |
          | 31    | content-type                |               |
          | 32    | cookie                      |               |
          | 33    | date                        |               |
          | 34    | etag                        |               |
          | 35    | expect                      |               |
          | 36    | expires                     |               |
          | 37    | from                        |               |
          | 38    | host                        |               |
          | 39    | if-match                    |               |
          | 40    | if-modified-since           |               |
          | 41    | if-none-match               |               |
          | 42    | if-range                    |               |
          | 43    | if-unmodified-since         |               |
          | 44    | last-modified               |               |
          | 45    | link                        |               |
          | 46    | location                    |               |
          | 47    | max-forwards                |               |
          | 48    | proxy-authenticate          |               |
          | 49    | proxy-authorization         |               |
          | 50    | range                       |               |
          | 51    | referer                     |               |
          | 52    | refresh                     |               |
          | 53    | retry-after                 |               |
          | 54    | server                      |               |
          | 55    | set-cookie                  |               |
          | 56    | strict-transport-security   |               |
          | 57    | transfer-encoding           |               |
          | 58    | user-agent                  |               |
          | 59    | vary                        |               |
          | 60    | via                         |               |
          | 61    | www-authenticate            |               |
          +-------+-----------------------------+---------------+
-/

/-- The static table, Appendix A, Table 1. Entry `i` (1-based) is
`staticTable[i-1]`. Entries with an empty value in the RFC have value `[]`. -/
def staticTable : List Field :=
  [ ⟨ascii ":authority", []⟩,                          -- 1
    ⟨ascii ":method", ascii "GET"⟩,                    -- 2
    ⟨ascii ":method", ascii "POST"⟩,                   -- 3
    ⟨ascii ":path", ascii "/"⟩,                        -- 4
    ⟨ascii ":path", ascii "/index.html"⟩,              -- 5
    ⟨ascii ":scheme", ascii "http"⟩,                   -- 6
    ⟨ascii ":scheme", ascii "https"⟩,                  -- 7
    ⟨ascii ":status", ascii "200"⟩,                    -- 8
    ⟨ascii ":status", ascii "204"⟩,                    -- 9
    ⟨ascii ":status", ascii "206"⟩,                    -- 10
    ⟨ascii ":status", ascii "304"⟩,                    -- 11
    ⟨ascii ":status", ascii "400"⟩,                    -- 12
    ⟨ascii ":status", ascii "404"⟩,                    -- 13
    ⟨ascii ":status", ascii "500"⟩,                    -- 14
    ⟨ascii "accept-charset", []⟩,                      -- 15
    ⟨ascii "accept-encoding", ascii "gzip, deflate"⟩,  -- 16
    ⟨ascii "accept-language", []⟩,                     -- 17
    ⟨ascii "accept-ranges", []⟩,                       -- 18
    ⟨ascii "accept", []⟩,                              -- 19
    ⟨ascii "access-control-allow-origin", []⟩,         -- 20
    ⟨ascii "age", []⟩,                                 -- 21
    ⟨ascii "allow", []⟩,                               -- 22
    ⟨ascii "authorization", []⟩,                       -- 23
    ⟨ascii "cache-control", []⟩,                       -- 24
    ⟨ascii "content-disposition", []⟩,                 -- 25
    ⟨ascii "content-encoding", []⟩,                    -- 26
    ⟨ascii "content-language", []⟩,                    -- 27
    ⟨ascii "content-length", []⟩,                      -- 28
    ⟨ascii "content-location", []⟩,                    -- 29
    ⟨ascii "content-range", []⟩,                       -- 30
    ⟨ascii "content-type", []⟩,                        -- 31
    ⟨ascii "cookie", []⟩,                              -- 32
    ⟨ascii "date", []⟩,                                -- 33
    ⟨ascii "etag", []⟩,                                -- 34
    ⟨ascii "expect", []⟩,                              -- 35
    ⟨ascii "expires", []⟩,                             -- 36
    ⟨ascii "from", []⟩,                                -- 37
    ⟨ascii "host", []⟩,                                -- 38
    ⟨ascii "if-match", []⟩,                            -- 39
    ⟨ascii "if-modified-since", []⟩,                   -- 40
    ⟨ascii "if-none-match", []⟩,                       -- 41
    ⟨ascii "if-range", []⟩,                            -- 42
    ⟨ascii "if-unmodified-since", []⟩,                 -- 43
    ⟨ascii "last-modified", []⟩,                       -- 44
    ⟨ascii "link", []⟩,                                -- 45
    ⟨ascii "location", []⟩,                            -- 46
    ⟨ascii "max-forwards", []⟩,                        -- 47
    ⟨ascii "proxy-authenticate", []⟩,                  -- 48
    ⟨ascii "proxy-authorization", []⟩,                 -- 49
    ⟨ascii "range", []⟩,                               -- 50
    ⟨ascii "referer", []⟩,                             -- 51
    ⟨ascii "refresh", []⟩,                             -- 52
    ⟨ascii "retry-after", []⟩,                         -- 53
    ⟨ascii "server", []⟩,                              -- 54
    ⟨ascii "set-cookie", []⟩,                          -- 55
    ⟨ascii "strict-transport-security", []⟩,           -- 56
    ⟨ascii "transfer-encoding", []⟩,                   -- 57
    ⟨ascii "user-agent", []⟩,                          -- 58
    ⟨ascii "vary", []⟩,                                -- 59
    ⟨ascii "via", []⟩,                                 -- 60
    ⟨ascii "www-authenticate", []⟩ ]                   -- 61

theorem staticTable_length : staticTable.length = 61 := rfl

/-! ## §4.1 Entry and table size -/

/- RFC 7541 §4.1, verbatim:

   The size of an entry is the sum of its name's length in octets (as
   defined in Section 5.2), its value's length in octets, and 32.

   The size of an entry is calculated using the length of its name and
   value without any Huffman encoding applied.
-/

/-- §4.1: the size of an entry is its name's length plus its value's length in
octets, plus 32, measured without Huffman encoding. -/
def entrySize (f : Field) : Nat := f.name.length + f.value.length + 32

/- RFC 7541 §4.1, verbatim:

   The size of the dynamic table is the sum of the size of its entries.
-/

/-- §4.1: the size of the dynamic table is the sum of its entries' sizes. -/
def tableSize (t : List Field) : Nat := (t.map entrySize).sum

/-! ## §5.1 Integer representation

An integer with an `N`-bit prefix starts in the low `N` bits of an octet whose
high `8 - N` bits belong to the representation (its pattern, or the `H` flag).
-/

/-- The value of a list of continuation octets (§5.1): the low 7 bits of each
octet, least significant group first. -/
abbrev contValue := PrefixInt.contValue

/-- The shape of the continuation octets (§5.1): one or more octets, the most
significant bit set on every octet except the last, clear on the last. This
is the prefix-int continuation list (`PrefixInt.isContList`). -/
abbrev ContShape (bs : Bytes) : Prop := PrefixInt.isContList bs = true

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

/-- §5.1: `bs` is a representation of the integer `v` with an `n`-bit prefix
(`1 ≤ n ≤ 8`), where the high `8 - n` bits of the first octet are `hi`: an
encoding the prefix-int encoder rule allows (`PrefixInt.EncoderMay`) for the
value with those flag bits.

If `v < 2^n - 1`, it is the prefix itself and nothing follows. Otherwise the
prefix is all ones and the continuation octets encode `v - (2^n - 1)`
(`intWire_cons_iff`). The continuation octets may end in groups of zero bits
(the RFC notes an encoder can send "a large number of zero values"); these
are valid encodings of the same value, and only an implementation limit can
reject them. -/
def IntWire (n hi v : Nat) (bs : Bytes) : Prop := PrefixInt.EncoderMayAt n hi v bs

instance decContShape (bs : Bytes) : Decidable (ContShape bs) :=
  inferInstanceAs (Decidable (PrefixInt.isContList bs = true))

instance decIntWire (n hi v : Nat) (bs : Bytes) : Decidable (IntWire n hi v bs) :=
  inferInstanceAs (Decidable (PrefixInt.EncoderMayAt n hi v bs))

/-- No integer representation is empty. -/
theorem intWire_nil {n hi v : Nat} : ¬ IntWire n hi v [] :=
  fun ⟨_, _, _, _, he, _⟩ => List.cons_ne_nil _ _ he.symm

/-- An integer representation names a prefix size the RFC defines. -/
theorem intWire_valid {n hi v : Nat} {bs : Bytes} (h : IntWire n hi v bs) : 1 ≤ n ∧ n ≤ 8 :=
  h.1

/-- §5.1, the representation octet by octet: the first octet keeps `hi` above
the prefix; a value below `2^n - 1` is the prefix alone; otherwise the prefix
is all ones and the continuation octets carry `v - (2^n - 1)`. -/
theorem intWire_cons_iff {n : Nat} (hn : 1 ≤ n ∧ n ≤ 8) (hi v : Nat) (b : UInt8) (rest : Bytes) :
    IntWire n hi v (b :: rest) ↔
      b.toNat / 2 ^ n = hi ∧
      if v < 2 ^ n - 1 then b.toNat % 2 ^ n = v ∧ rest = []
      else b.toNat % 2 ^ n = 2 ^ n - 1 ∧ ContShape rest ∧
        contValue rest = v - (2 ^ n - 1) :=
  PrefixInt.encoderMayAt_cons_iff hn hi v b rest

/-- The uses of integers (§5.1, and erratum 5094 adding the table size). An
implementation may set a different limit for each use (§5.1). -/
inductive IntUse where
  /-- The index in an indexed header field (§6.1). -/
  | fieldIndex
  /-- The name index in a literal header field (§6.2). -/
  | nameIndex
  /-- A string literal's length (§5.2); this is the string length limit of
  §7.4. -/
  | stringLength
  /-- The new maximum size in a dynamic table size update (§6.3). -/
  | maxSize
  deriving DecidableEq, Repr

/-- Which integer encodings a side accepts, by use, value and octet length.
The encoder side accepts every encoding; the decoder side applies its
implementation limits. -/
abbrev IntPolicy := IntUse → (value : Nat) → (octets : Nat) → Prop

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

/-- A decoder's implementation limits (§5.1, §7.4): for each use, the largest
value and the largest number of octets (prefix octet included) it accepts. -/
structure Limits where
  maxValue : IntUse → Nat
  maxOctets : IntUse → Nat

/-- §5.1: "Integer encodings that exceed implementation limits -- in value or
octet length -- MUST be treated as decoding errors." -/
def Limits.policy (L : Limits) : IntPolicy :=
  fun u v k => v ≤ L.maxValue u ∧ k ≤ L.maxOctets u

/-- An encoder may send any valid integer encoding (§5.1). -/
def anyInt : IntPolicy := fun _ _ _ => True

/-- An integer encoding of `v` that the policy accepts for use `u`. -/
def IntIn (P : IntPolicy) (u : IntUse) (n hi v : Nat) (bs : Bytes) : Prop :=
  IntWire n hi v bs ∧ P u v bs.length

/-! ## Appendix B: the Huffman code -/

/- RFC 7541 §5.2, verbatim:

   String literals that use Huffman encoding are encoded with the
   Huffman code defined in Appendix B (see examples for requests in
   Appendix C.4 and for responses in Appendix C.6).  The encoded data is
   the bitwise concatenation of the codes corresponding to each octet of
   the string literal.

   As the Huffman-encoded data doesn't always end at an octet boundary,
   some padding is inserted after it, up to the next octet boundary.  To
   prevent this padding from being misinterpreted as part of the string
   literal, the most significant bits of the code corresponding to the
   EOS (end-of-string) symbol are used.

   Upon decoding, an incomplete code at the end of the encoded data is
   to be considered as padding and discarded.  A padding strictly longer
   than 7 bits MUST be treated as a decoding error.  A padding not
   corresponding to the most significant bits of the code for the EOS
   symbol MUST be treated as a decoding error.  A Huffman-encoded string
   literal containing the EOS symbol MUST be treated as a decoding
   error.
-/

/-- §5.2: the Huffman-encoded data `data` decodes to the octets `s`: the codes
of `s` (Appendix B) followed by at most 7 bits of padding that are a prefix of
the EOS code. The Huffman spec owns the code and this relation. -/
abbrev HuffDecodes := Fictionet.Spec.Huffman.HuffmanDecodesTo

/-! ## §5.2 String literals -/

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

/-- §5.2: `bs` is a string literal representing the octets `s`: the `H` flag,
the string length as an integer with a 7-bit prefix, then exactly that many
octets of string data. With `H = 0` the data is the raw octets of `s`; with
`H = 1` it is the Huffman encoding of `s`. -/
def StrWire (P : IntPolicy) (s bs : Bytes) : Prop :=
  ∃ (h : Bool) (len : Nat) (hdr data : Bytes),
    bs = hdr ++ data ∧
    IntIn P .stringLength 7 (if h then 1 else 0) len hdr ∧
    data.length = len ∧
    (if h then HuffDecodes data s else data = s)

/-! ## §2.4, §6 Representations -/

/- RFC 7541 §2.4, verbatim:

   Three different literal representations are defined:

   o  A literal representation that adds the header field as a new entry
      at the beginning of the dynamic table (see Section 6.2.1).

   o  A literal representation that does not add the header field to the
      dynamic table (see Section 6.2.2).

   o  A literal representation that does not add the header field to the
      dynamic table, with the additional stipulation that this header
      field always use a literal representation, in particular when re-
      encoded by an intermediary (see Section 6.2.3).  This
      representation is intended for protecting header field values that
      are not to be put at risk by compressing them (see Section 7.1.3
      for more details).
-/

/-- The three literal forms (§2.4, §6.2). -/
inductive LitKind where
  /-- §6.2.1: appended to the header list and inserted into the dynamic
  table. Pattern `01`, 6-bit index prefix. -/
  | incremental
  /-- §6.2.2: appended without changing the dynamic table. Pattern `0000`,
  4-bit index prefix. -/
  | withoutIndexing
  /-- §6.2.3: appended without changing the dynamic table, and must keep this
  representation when re-encoded. Pattern `0001`, 4-bit index prefix. -/
  | neverIndexed
  deriving DecidableEq, Repr

/- RFC 7541 §6.2.1, verbatim:

   A literal header field with incremental indexing representation
   starts with the '01' 2-bit pattern.
-/
/- RFC 7541 §6.2.2, verbatim:

   A literal header field without indexing representation starts with
   the '0000' 4-bit pattern.
-/
/- RFC 7541 §6.2.3, verbatim:

   A literal header field never-indexed representation starts with the
   '0001' 4-bit pattern.
-/

/-- The prefix size of a literal form's name index (§6.2.1, §6.2.2,
§6.2.3). -/
def LitKind.prefixBits : LitKind → Nat
  | .incremental => 6
  | .withoutIndexing => 4
  | .neverIndexed => 4

/-- The bits above the name index prefix: `01`, `0000` or `0001`. -/
def LitKind.pattern : LitKind → Nat
  | .incremental => 1
  | .withoutIndexing => 0
  | .neverIndexed => 1

/-- How a literal gives its name: by a non-zero index into the address space,
or as a string literal (§6.2). -/
inductive NameSrc where
  | index (i : Nat)
  | literal (name : Bytes)
  deriving DecidableEq, Repr

/- RFC 7541 §2.4, verbatim:

   An encoded header field can be represented either as an index or as a
   literal.
-/
/- RFC 7541 §6.1, verbatim:

                      Figure 5: Indexed Header Field
   An indexed header field starts with the '1' 1-bit pattern, followed
   by the index of the matching header field, represented as an integer
   with a 7-bit prefix (see Section 5.1).
-/
/- RFC 7541 §6.3, verbatim:

   A dynamic table size update starts with the '001' 3-bit pattern,
   followed by the new maximum size, represented as an integer with a
   5-bit prefix (see Section 5.1).
-/

/-- One instruction of a header block: a header field representation (§6.1,
§6.2) or a dynamic table size update (§6.3). String fields hold the decoded
octets; the wire relation below says which encodings stand for them. -/
inductive Rep where
  | indexed (i : Nat)
  | literal (kind : LitKind) (name : NameSrc) (value : Bytes)
  | sizeUpdate (maxSize : Nat)
  deriving DecidableEq, Repr

def Rep.isSizeUpdate : Rep → Bool
  | .sizeUpdate _ => true
  | _ => false

/- RFC 7541 §6.1, verbatim:

   The index value of 0 is not used.  It MUST be treated as a decoding
   error if found in an indexed header field representation.
-/

/- RFC 7541 §6.1, verbatim:

   An indexed header field representation identifies an entry in either
   the static table or the dynamic table (see Section 2.3).

   An indexed header field representation causes a header field to be
   added to the decoded header list, as described in Section 3.2.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 1 |        Index (7+)         |
   +---+---------------------------+

                      Figure 5: Indexed Header Field
   An indexed header field starts with the '1' 1-bit pattern, followed
   by the index of the matching header field, represented as an integer
   with a 7-bit prefix (see Section 5.1).

   The index value of 0 is not used.  It MUST be treated as a decoding
   error if found in an indexed header field representation.
-/
/- RFC 7541 §6.2.1, verbatim:

   A literal header field with incremental indexing representation
   results in appending a header field to the decoded header list and
   inserting it as a new entry into the dynamic table.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 0 | 1 |      Index (6+)       |
   +---+---+-----------------------+
   | H |     Value Length (7+)     |
   +---+---------------------------+
   | Value String (Length octets)  |
   +-------------------------------+

    Figure 6: Literal Header Field with Incremental Indexing -- Indexed
                                   Name
     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 0 | 1 |           0           |
   +---+---+-----------------------+
   | H |     Name Length (7+)      |
   +---+---------------------------+
   |  Name String (Length octets)  |
   +---+---------------------------+
   | H |     Value Length (7+)     |
   +---+---------------------------+
   | Value String (Length octets)  |
   +-------------------------------+

   Figure 7: Literal Header Field with Incremental Indexing -- New Name

   A literal header field with incremental indexing representation
   starts with the '01' 2-bit pattern.

   If the header field name matches the header field name of an entry
   stored in the static table or the dynamic table, the header field
   name can be represented using the index of that entry.  In this case,
   the index of the entry is represented as an integer with a 6-bit
   prefix (see Section 5.1).  This value is always non-zero.

   Otherwise, the header field name is represented as a string literal
   (see Section 5.2).  A value 0 is used in place of the 6-bit index,
   followed by the header field name.

   Either form of header field name representation is followed by the
   header field value represented as a string literal (see Section 5.2).
-/
/- RFC 7541 §6.2.2, verbatim:

   A literal header field without indexing representation results in
   appending a header field to the decoded header list without altering
   the dynamic table.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 0 | 0 | 0 | 0 |  Index (4+)   |
   +---+---+-----------------------+
   | H |     Value Length (7+)     |
   +---+---------------------------+
   | Value String (Length octets)  |
   +-------------------------------+

      Figure 8: Literal Header Field without Indexing -- Indexed Name
     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 0 | 0 | 0 | 0 |       0       |
   +---+---+-----------------------+
   | H |     Name Length (7+)      |
   +---+---------------------------+
   |  Name String (Length octets)  |
   +---+---------------------------+
   | H |     Value Length (7+)     |
   +---+---------------------------+
   | Value String (Length octets)  |
   +-------------------------------+

        Figure 9: Literal Header Field without Indexing -- New Name

   A literal header field without indexing representation starts with
   the '0000' 4-bit pattern.

   If the header field name matches the header field name of an entry
   stored in the static table or the dynamic table, the header field
   name can be represented using the index of that entry.  In this case,
   the index of the entry is represented as an integer with a 4-bit
   prefix (see Section 5.1).  This value is always non-zero.

   Otherwise, the header field name is represented as a string literal
   (see Section 5.2).  A value 0 is used in place of the 4-bit index,
   followed by the header field name.

   Either form of header field name representation is followed by the
   header field value represented as a string literal (see Section 5.2).
-/
/- RFC 7541 §6.2.3, verbatim:

   A literal header field never-indexed representation results in
   appending a header field to the decoded header list without altering
   the dynamic table.  Intermediaries MUST use the same representation
   for encoding this header field.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 0 | 0 | 0 | 1 |  Index (4+)   |
   +---+---+-----------------------+
   | H |     Value Length (7+)     |
   +---+---------------------------+
   | Value String (Length octets)  |
   +-------------------------------+

       Figure 10: Literal Header Field Never Indexed -- Indexed Name
     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 0 | 0 | 0 | 1 |       0       |
   +---+---+-----------------------+
   | H |     Name Length (7+)      |
   +---+---------------------------+
   |  Name String (Length octets)  |
   +---+---------------------------+
   | H |     Value Length (7+)     |
   +---+---------------------------+
   | Value String (Length octets)  |
   +-------------------------------+

         Figure 11: Literal Header Field Never Indexed -- New Name

   A literal header field never-indexed representation starts with the
   '0001' 4-bit pattern.

   When a header field is represented as a literal header field never
   indexed, it MUST always be encoded with this specific literal
   representation.  In particular, when a peer sends a header field that
   it received represented as a literal header field never indexed, it
   MUST use the same representation to forward this header field.

   This representation is intended for protecting header field values
   that are not to be put at risk by compressing them (see Section 7.1
   for more details).

   The encoding of the representation is identical to the literal header
   field without indexing (see Section 6.2.2).
-/
/- RFC 7541 §6.3, verbatim:

   A dynamic table size update signals a change to the size of the
   dynamic table.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 0 | 0 | 1 |   Max size (5+)   |
   +---+---------------------------+

               Figure 12: Maximum Dynamic Table Size Change

   A dynamic table size update starts with the '001' 3-bit pattern,
   followed by the new maximum size, represented as an integer with a
   5-bit prefix (see Section 5.1).

   The new maximum size MUST be lower than or equal to the limit
   determined by the protocol using HPACK.  A value that exceeds this
   limit MUST be treated as a decoding error.  In HTTP/2, this limit is
   the last value of the SETTINGS_HEADER_TABLE_SIZE parameter (see
   Section 6.5.2 of [HTTP2]) received from the decoder and acknowledged
   by the encoder (see Section 6.5.3 of [HTTP2]).

   Reducing the maximum size of the dynamic table can cause entries to
   be evicted (see Section 4.3).
-/

/-- §6: the octets `bs` are one encoding of the instruction `r`.

* §6.1 indexed: pattern `1`, the index with a 7-bit prefix. The index 0 "MUST
  be treated as a decoding error"; no encoding stands for `indexed 0`.
* §6.2.1-6.2.3 literal with an indexed name: the pattern, the name index
  (always non-zero) with a 6- or 4-bit prefix, then the value string.
* §6.2.1-6.2.3 literal with a new name: the pattern, the value 0 in place of
  the name index (an integer with the same prefix, so §5.1's limits on the
  name index apply to it), then the name string, then the value string.
* §6.3 size update: pattern `001`, the new maximum size with a 5-bit prefix.
-/
def RepWire (P : IntPolicy) : Rep → Bytes → Prop
  | .indexed i, bs => i ≠ 0 ∧ IntIn P .fieldIndex 7 1 i bs
  | .literal k (.index i) v, bs =>
    i ≠ 0 ∧ ∃ a b, bs = a ++ b ∧
      IntIn P .nameIndex k.prefixBits k.pattern i a ∧ StrWire P v b
  | .literal k (.literal nm) v, bs =>
    ∃ a b c, bs = a ++ b ++ c ∧
      IntIn P .nameIndex k.prefixBits k.pattern 0 a ∧ StrWire P nm b ∧ StrWire P v c
  | .sizeUpdate m, bs => IntIn P .maxSize 5 1 m bs

/- RFC 7541 §3.1, verbatim:

   A header block is the concatenation of header field representations.
   The different possible header field representations are described in
   Section 6.
-/

/-- §3.1: a header block is the concatenation of its instructions'
encodings. -/
def BlockWire (P : IntPolicy) : List Rep → Bytes → Prop
  | [], bs => bs = []
  | r :: rs, bs => ∃ a b, bs = a ++ b ∧ RepWire P r a ∧ BlockWire P rs b

/-! ## §3.2 Processing -/

/- RFC 7541 §6.2.3, verbatim:

   A literal header field never-indexed representation results in
   appending a header field to the decoded header list without altering
   the dynamic table.  Intermediaries MUST use the same representation
   for encoding this header field.
-/
/- RFC 7541 §3.2, verbatim:

   A _literal representation_ that is _not added_ to the dynamic table
   entails the following action:
-/

/-- A decoded header field, with whether it arrived as a never-indexed
literal. That flag is what an intermediary needs to obey §6.2.3 and §7.1.3
when it forwards the field. -/
structure Decoded where
  field : Field
  neverIndexed : Bool
  deriving DecidableEq, Repr

/-! ## The encoder -/

/- RFC 7541 §2, verbatim:

   This specification does not describe a specific algorithm for an
   encoder.  Instead, it defines precisely how a decoder is expected to
   operate, allowing encoders to produce any encoding that this
   definition permits.
-/
/- RFC 7541 §2.1, verbatim:

   HPACK preserves the ordering of header fields inside the header list.
   An encoder MUST order header field representations in the header
   block according to their ordering in the original header list.  A
   decoder MUST order header fields in the decoded header list according
   to their ordering in the header block.
-/

/-- A header field to encode, with whether it must be sent as a never-indexed
literal: a field the application marks sensitive, or one an intermediary
received as never-indexed (§6.2.3, §7.1.3). -/
structure Input where
  field : Field
  neverIndexed : Bool
  deriving DecidableEq, Repr

end Hpack
