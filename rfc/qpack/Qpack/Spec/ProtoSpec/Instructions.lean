module

public import Qpack.Spec.ProtoSpec.Static

section

@[expose] public section

namespace Qpack

/-! ## Prefixed integers (Section 4.1.1, RFC 7541 Section 5.1)

The representation is the prefix-int spec's. QPACK writes each instruction's
pattern as a byte mask already in place above the prefix (`hi`, for example
`0xC0`), where the prefix-int encoder takes the flag bits as a number to
shift; `intEncode_rfcEncode` is that conversion. QPACK's per-use limits and
their 62-bit floor are stated below. -/

/- RFC 7541 §5.1, verbatim:

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

/-- RFC 7541 Section 5.1, the encoding pseudocode: integer `v` with an `n`-bit
prefix, where `hi` holds the bits of the first octet above the prefix. If
`v < 2^n - 1` it fits in the prefix; otherwise the prefix is all ones and
`v - (2^n - 1)` follows in the prefix-int continuation octets
(`PrefixInt.contEncode`). This supplies a shortest encoding; Section 5.1 also
permits zero extension. -/
def intEncode (n hi v : Nat) : Bytes :=
  if v < 2 ^ n - 1 then [(hi + v).toUInt8]
  else (hi + (2 ^ n - 1)).toUInt8 :: PrefixInt.contEncode (v - (2 ^ n - 1))

/- RFC 7541 §5.1, verbatim:

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

/-- Every place QPACK carries an integer. RFC 7541 Section 5.1: "Different
limits can be set for each of the different uses of integers". -/
inductive IntUse where
  | capacity
  | nameIndex
  | duplicateIndex
  | stringLength
  | streamId
  | increment
  | requiredInsertCount
  | deltaBase
  | fieldIndex
  deriving DecidableEq, Repr

/- RFC 9204 §4.1.1, verbatim:

   QPACK implementations MUST be able to decode integers up to and
   including 62 bits long.
-/

/- RFC 9204 §7.4, verbatim:

   An implementation has to set a limit for the values it accepts for
   integers, as well as for the encoded length; see Section 4.1.1.  In
   the same way, it has to set a limit to the length it accepts for
   string literals; see Section 4.1.2.  These limits SHOULD be large
   enough to process the largest individual field the HTTP
   implementation can be configured to accept.
-/

/-- Implementation limits (Section 7.4, RFC 7541 Section 5.1). A decoder
picks them; an integer or string past them is a decoding error. The floors
are what Section 4.1.1 requires: "QPACK implementations MUST be able to
decode integers up to and including 62 bits long", so every value below 2^62
is accepted, and so is its shortest encoding, which takes at most nine
continuation octets for every prefix size QPACK uses (2^62 - 1 minus at most
255 still needs 56 or more bits, and 63 bits fill nine octets). Section 7.4
puts no floor on string length (its "large enough" is a SHOULD, stated by
`Limits.CoversField`). -/
structure Limits where
  maxValue : IntUse → Nat
  maxOctets : IntUse → Nat
  maxStringLength : Nat
  value_floor : ∀ u, 2 ^ 62 - 1 ≤ maxValue u
  octets_floor : ∀ u, 9 ≤ maxOctets u

/-- Raise a parser's string budget to cover a protocol-derived allowance.
The integer budget covers that length as well. Ten continuation octets cover
the conservative Huffman allowance for every advertised sixty-two-bit table
capacity. Existing larger integer and continuation limits are preserved. -/
def Limits.withStringBudget (limits : Limits) (budget : Nat) : Limits where
  maxValue := fun use => max (limits.maxValue use) budget
  maxOctets := fun use => max (limits.maxOctets use) 10
  maxStringLength := max limits.maxStringLength budget
  value_floor := fun use => Nat.le_trans (limits.value_floor use) (Nat.le_max_left _ _)
  octets_floor := fun use => Nat.le_trans (limits.octets_floor use) (Nat.le_max_left _ _)

/- RFC 9204 §7.4, verbatim:

   An implementation has to set a limit for the values it accepts for
   integers, as well as for the encoded length; see Section 4.1.1.  In
   the same way, it has to set a limit to the length it accepts for
   string literals; see Section 4.1.2.  These limits SHOULD be large
   enough to process the largest individual field the HTTP
   implementation can be configured to accept.
-/

/-- Section 7.4, on the limits for integers and string literals: "These limits
SHOULD be large enough to process the largest individual field the HTTP
implementation can be configured to accept." `largest` is the length in octets
of the longest string literal such a field can carry on the wire. `Limits`
holds the MUST floors; this is the recommended one, stated apart from them. -/
def Limits.CoversField (limits : Limits) (largest : Nat) : Prop :=
  largest ≤ limits.maxStringLength

/- RFC 9204 §2.1.3, verbatim:

   To avoid these deadlocks, an encoder SHOULD NOT write an instruction
   unless sufficient stream and connection flow-control credit is
   available for the entire instruction.
-/

/-- RFC 9204 Section 2.1.3: "an encoder SHOULD NOT write an instruction unless sufficient
stream and connection flow-control credit is available for the entire
instruction." The credits are the transport's (RFC 9000 section 4), in octets. -/
def EncoderCreditSufficient (instructionLength streamCredit connectionCredit : Nat) : Prop :=
  instructionLength ≤ streamCredit ∧ instructionLength ≤ connectionCredit

/- RFC 9204 §2.2.1, verbatim:

   While blocked, encoded field section data SHOULD remain in the
   blocked stream's flow-control window.  This data is unusable until
   the stream becomes unblocked, and releasing the flow control
   prematurely makes the decoder vulnerable to memory exhaustion
   attacks.  A stream becomes unblocked when the Insert Count becomes
   greater than or equal to the Required Insert Count for all encoded
   field sections the decoder has started reading from the stream.
-/

/-- Section 2.2.1: "While blocked, encoded field section data SHOULD remain in the
blocked stream's flow-control window." `released` says the decoder returned the
flow-control credit for that data to the peer. -/
def BlockedSectionHeld (blocked released : Bool) : Prop :=
  blocked = true → released = false

/-- Why reading failed. `truncated`: the input ended inside an element.
`overLimit`: an integer or string length is past the `Limits`.
`badHuffman`: Huffman data that is the encoding of no string. -/
inductive Fail where
  | truncated
  | overLimit
  | badHuffman
  deriving DecidableEq, Repr

deriving instance DecidableEq for Except

/-- The prefix-int limits of one integer use. QPACK's `maxOctets` counts
continuation octets only; the prefix-int limit counts the prefix octet too, so
it is one more. -/
def Limits.forUse (lim : Limits) (u : IntUse) : PrefixInt.Limits :=
  ⟨lim.maxValue u, lim.maxOctets u + 1⟩

/- RFC 7541 §5.1, verbatim:

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

/-- RFC 7541 Section 5.1, the decoding pseudocode, continuation octets: the
prefix-int reference reader (`PrefixInt.readCont`) under this use's limits,
with `count` continuation octets read so far. It adds `(B & 127) * 2^M` per
octet while the top bit is set. A count of continuation octets or a value past
the limits fails at once (`overLimit`), since later octets can only keep or
raise both; input that ends first is `truncated`. -/
def readIntCont (lim : Limits) (u : IntUse) (acc m count : Nat) (bs : Bytes) :
    Except Fail (Nat × Bytes) :=
  match PrefixInt.readCont (lim.forUse u) acc m (count + 1) bs with
  | .value v rest => .ok (v, rest)
  | .needMore => .error .truncated
  | .decodingError => .error .overLimit

/- RFC 7541 §5.1, verbatim:

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

/-- RFC 7541 Section 5.1: an integer with an `n`-bit prefix in the low bits of
`b0`, continuation octets taken from `rest`. -/
def readInt (lim : Limits) (u : IntUse) (n : Nat) (b0 : UInt8) (rest : Bytes) :
    Except Fail (Nat × Bytes) :=
  let p := b0.toNat % 2 ^ n
  if p < 2 ^ n - 1 then .ok (p, rest) else readIntCont lim u (2 ^ n - 1) 0 0 rest

/-! ## String literals (Section 4.1.2, RFC 7541 Section 5.2) -/

/- RFC 9204 §4.1.2, verbatim:

   The string literal defined by Section 5.2 of [RFC7541] is also used
   throughout.  This string format includes optional Huffman encoding.

   HPACK defines string literals to begin on a byte boundary.  They
   begin with a single bit flag, denoted as 'H' in this document
   (indicating whether the string is Huffman encoded), followed by the
   string length encoded as a 7-bit prefix integer, and finally the
   indicated number of bytes of data.  When Huffman encoding is enabled,
   the Huffman table from Appendix B of [RFC7541] is used without
   modification and the indicated length is the size of the string after
   encoding.

   This document expands the definition of string literals by permitting
   them to begin other than on a byte boundary.  An "N-bit prefix string
   literal" begins mid-byte, with the first (8-N) bits allocated to a
   previous field.  The string uses one bit for the Huffman flag,
   followed by the length of the encoded string as a (N-1)-bit prefix
   integer.  The prefix size, N, can have a value between 2 and 8,
   inclusive.  The remainder of the string literal is unmodified.

   A string literal without a prefix length noted is an 8-bit prefix
   string literal and follows the definitions in [RFC7541] without
   modification.
-/

/-- Section 4.1.2: an `N`-bit prefix string literal (2 ≤ N ≤ 8). In the first
octet, the bit worth `2^(N-1)` is the Huffman flag H and the low `N-1` bits
start the length; `hi` holds the bits above. The length counts the octets
that follow, after Huffman encoding when H is set. An encoder chooses H. -/
def strEncode (N hi : Nat) (huff : Bool) (s : Bytes) : Bytes :=
  let data := if huff then huffmanEncode s else s
  intEncode (N - 1) (hi + (if huff then 2 ^ (N - 1) else 0)) data.length ++ data

/- RFC 9204 §4.1.2, verbatim:

   The string literal defined by Section 5.2 of [RFC7541] is also used
   throughout.  This string format includes optional Huffman encoding.

   HPACK defines string literals to begin on a byte boundary.  They
   begin with a single bit flag, denoted as 'H' in this document
   (indicating whether the string is Huffman encoded), followed by the
   string length encoded as a 7-bit prefix integer, and finally the
   indicated number of bytes of data.  When Huffman encoding is enabled,
   the Huffman table from Appendix B of [RFC7541] is used without
   modification and the indicated length is the size of the string after
   encoding.

   This document expands the definition of string literals by permitting
   them to begin other than on a byte boundary.  An "N-bit prefix string
   literal" begins mid-byte, with the first (8-N) bits allocated to a
   previous field.  The string uses one bit for the Huffman flag,
   followed by the length of the encoded string as a (N-1)-bit prefix
   integer.  The prefix size, N, can have a value between 2 and 8,
   inclusive.  The remainder of the string literal is unmodified.

   A string literal without a prefix length noted is an 8-bit prefix
   string literal and follows the definitions in [RFC7541] without
   modification.
-/

/-- Section 4.1.2, decoding an `N`-bit prefix string literal whose first octet
is `b0`. The length field is limited as an integer and as a string length. -/
def readStr (lim : Limits) (N : Nat) (b0 : UInt8) (rest : Bytes) : Except Fail (Bytes × Bytes) :=
  let h := (b0.toNat / 2 ^ (N - 1)) % 2 == 1
  match readInt lim .stringLength (N - 1) b0 rest with
  | .error e => .error e
  | .ok (len, rest) =>
    if len > lim.maxStringLength then .error .overLimit
    else if rest.length < len then .error .truncated
    else
      let data := rest.take len
      if h then
        match huffmanDecode data with
        | some s => .ok (s, rest.drop len)
        | none => .error .badHuffman
      else .ok (data, rest.drop len)

/- RFC 9204 §4.1.2, verbatim:

   A string literal without a prefix length noted is an 8-bit prefix
   string literal and follows the definitions in [RFC7541] without
   modification.
-/

/-- An 8-bit prefix string literal (Section 4.1.2: "A string literal without
a prefix length noted is an 8-bit prefix string literal"). -/
def readStr8 (lim : Limits) : Bytes → Except Fail (Bytes × Bytes)
  | [] => .error .truncated
  | b :: bs => readStr lim 8 b bs

/-! ## Dynamic table (Section 3.2) -/

/- RFC 9204 §3.2, verbatim:

   The dynamic table consists of a list of field lines maintained in
   first-in, first-out order.  A QPACK encoder and decoder share a
   dynamic table that is initially empty.  The encoder adds entries to
   the dynamic table and sends them to the decoder via instructions on
   the encoder stream; see Section 4.3.

   The dynamic table can contain duplicate entries (i.e., entries with
   the same name and same value).  Therefore, duplicate entries MUST NOT
   be treated as an error by the decoder.

   Dynamic table entries can have empty values.
-/


/-! ## Encoder instructions (Section 4.3) -/

/- RFC 9204 §3.2.5, verbatim:

   Relative indices begin at zero and increase in the opposite direction
   from the absolute index.  Determining which entry has a relative
   index of 0 depends on the context of the reference.

   In encoder instructions (Section 4.3), a relative index of 0 refers
   to the most recently inserted value in the dynamic table.  Note that
   this means the entry referenced by a given relative index will change
   while interpreting instructions on the encoder stream.

         +-----+---------------+-------+
         | n-1 |      ...      |   d   |  Absolute Index
         + - - +---------------+ - - - +
         |  0  |      ...      | n-d-1 |  Relative Index
         +-----+---------------+-------+
         ^                             |
         |                             V
   Insertion Point               Dropping Point

   n = count of entries inserted
   d = count of entries dropped

         Figure 2: Example Dynamic Table Indexing - Encoder Stream

   Unlike in encoder instructions, relative indices in field line
   representations are relative to the Base at the beginning of the
   encoded field section; see Section 4.5.1.  This ensures that
   references are stable even if encoded field sections and dynamic
   table updates are processed out of order.

   In a field line representation, a relative index of 0 refers to the
   entry with absolute index equal to Base - 1.

                  Base
                   |
                   V
       +-----+-----+-----+-----+-------+
       | n-1 | n-2 | n-3 | ... |   d   |  Absolute Index
       +-----+-----+  -  +-----+   -   +
                   |  0  | ... | n-d-3 |  Relative Index
                   +-----+-----+-------+

   n = count of entries inserted
   d = count of entries dropped
   In this example, Base = n - 2

        Figure 3: Example Dynamic Table Indexing - Relative Index in
                               Representation
-/

/-- A name reference in an encoder instruction: T=1 is the static table,
T=0 a relative index (Section 3.2.5, encoder-stream sense). -/
inductive InsRef where
  | static (index : Nat)
  | dynamic (relative : Nat)
  deriving DecidableEq, Repr

inductive EncoderInstr where
  /-- Section 4.3.1, `001` + capacity (5+). -/
  | setCapacity (capacity : Nat)
  /-- Section 4.3.2, `1 T` + name index (6+), then the value (8-bit prefix
  string literal). -/
  | insertNameRef (name : InsRef) (value : Bytes)
  /-- Section 4.3.3, `01` + name (6-bit prefix string literal), then the value
  (8-bit prefix string literal). -/
  | insertLiteral (name value : Bytes)
  /-- Section 4.3.4, `000` + relative index (5+). -/
  | duplicate (relative : Nat)
  deriving DecidableEq, Repr

/- RFC 9204 §4.3, verbatim:

   An encoder sends encoder instructions on the encoder stream to set
   the capacity of the dynamic table and add dynamic table entries.
   Instructions adding table entries can use existing entries to avoid
   transmitting redundant information.  The name can be transmitted as a
   reference to an existing entry in the static or the dynamic table or
   as a string literal.  For entries that already exist in the dynamic
   table, the full entry can also be used by reference, creating a
   duplicate entry.
-/

/-- Sections 4.1 and 4.3: one encoding of an encoder instruction, using
shortest integers and either Huffman choice (`h1` for the first string,
`h2` for the second). `EncoderInstrOctets` describes every permitted form. -/
def EncoderInstr.encode : EncoderInstr → Bool → Bool → Bytes
  | .setCapacity c, _, _ => intEncode 5 0x20 c
  | .insertNameRef (.static i) v, h, _ => intEncode 6 0xC0 i ++ strEncode 8 0 h v
  | .insertNameRef (.dynamic r) v, h, _ => intEncode 6 0x80 r ++ strEncode 8 0 h v
  | .insertLiteral n v, h1, h2 => strEncode 6 0x40 h1 n ++ strEncode 8 0 h2 v
  | .duplicate r, _, _ => intEncode 5 0x00 r

/-- Decoding one encoder instruction. The first octet's top bits pick the
instruction, and every octet value starts one: `1` Insert with Name
Reference, `01` Insert with Literal Name, `001` Set Dynamic Table Capacity,
`000` Duplicate. -/
def parseEncoderInstr (lim : Limits) : Bytes → Except Fail (EncoderInstr × Bytes)
  | [] => .error .truncated
  | b :: bs =>
    let x := b.toNat
    if x ≥ 0x80 then
      match readInt lim .nameIndex 6 b bs with
      | .error e => .error e
      | .ok (i, r) =>
        match readStr8 lim r with
        | .error e => .error e
        | .ok (v, r) =>
          let ref := if (x / 0x40) % 2 == 1 then InsRef.static i else InsRef.dynamic i
          .ok (.insertNameRef ref v, r)
    else if x ≥ 0x40 then
      match readStr lim 6 b bs with
      | .error e => .error e
      | .ok (n, r) =>
        match readStr8 lim r with
        | .error e => .error e
        | .ok (v, r) => .ok (.insertLiteral n v, r)
    else if x ≥ 0x20 then
      match readInt lim .capacity 5 b bs with
      | .error e => .error e
      | .ok (c, r) => .ok (.setCapacity c, r)
    else
      match readInt lim .duplicateIndex 5 b bs with
      | .error e => .error e
      | .ok (i, r) => .ok (.duplicate i, r)

/-! ## Decoder instructions (Section 4.4) -/

/- RFC 9204 §4.4, verbatim:

   A decoder sends decoder instructions on the decoder stream to inform
   the encoder about the processing of field sections and table updates
   to ensure consistency of the dynamic table.
-/


inductive DecoderInstr where
  /-- Section 4.4.1, `1` + stream ID (7+). -/
  | sectionAck (streamId : Nat)
  /-- Section 4.4.2, `01` + stream ID (6+). -/
  | streamCancel (streamId : Nat)
  /-- Section 4.4.3, `00` + increment (6+). -/
  | insertCountIncrement (increment : Nat)
  deriving DecidableEq, Repr

/- RFC 9204 §4.4, verbatim:

   A decoder sends decoder instructions on the decoder stream to inform
   the encoder about the processing of field sections and table updates
   to ensure consistency of the dynamic table.
-/

/-- Sections 4.1 and 4.4: a shortest encoding of decoder feedback;
`DecoderInstrOctets` describes every permitted form. -/
def DecoderInstr.encode : DecoderInstr → Bytes
  | .sectionAck s => intEncode 7 0x80 s
  | .streamCancel s => intEncode 6 0x40 s
  | .insertCountIncrement k => intEncode 6 0x00 k

/-- Decoding one decoder instruction: `1` Section Acknowledgment, `01` Stream
Cancellation, `00` Insert Count Increment. -/
def parseDecoderInstr (lim : Limits) : Bytes → Except Fail (DecoderInstr × Bytes)
  | [] => .error .truncated
  | b :: bs =>
    let x := b.toNat
    if x ≥ 0x80 then
      match readInt lim .streamId 7 b bs with
      | .error e => .error e
      | .ok (s, r) => .ok (.sectionAck s, r)
    else if x ≥ 0x40 then
      match readInt lim .streamId 6 b bs with
      | .error e => .error e
      | .ok (s, r) => .ok (.streamCancel s, r)
    else
      match readInt lim .increment 6 b bs with
      | .error e => .error e
      | .ok (k, r) => .ok (.insertCountIncrement k, r)

/-! ## Field line representations (Section 4.5) -/

/- RFC 9204 §4.5.4, verbatim:

   A literal field line with name reference representation encodes a
   field line where the field name matches the field name of an entry in
   the static table or the field name of an entry in the dynamic table
   with an absolute index less than the value of the Base.

        0   1   2   3   4   5   6   7
      +---+---+---+---+---+---+---+---+
      | 0 | 1 | N | T |Name Index (4+)|
      +---+---+---+---+---------------+
      | H |     Value Length (7+)     |
      +---+---------------------------+
      |  Value String (Length bytes)  |
      +-------------------------------+

             Figure 15: Literal Field Line with Name Reference

   This representation starts with the '01' 2-bit pattern.  The
   following bit, 'N', indicates whether an intermediary is permitted to
   add this field line to the dynamic table on subsequent hops.  When
   the 'N' bit is set, the encoded field line MUST always be encoded
   with a literal representation.  In particular, when a peer sends a
   field line that it received represented as a literal field line with
   the 'N' bit set, it MUST use a literal representation to forward this
   field line.  This bit is intended for protecting field values that
   are not to be put at risk by compressing them; see Section 7.1 for
   more details.

   The fourth ('T') bit indicates whether the reference is to the static
   or dynamic table.  The 4-bit prefix integer (Section 4.1.1) that
   follows is used to locate the table entry for the field name.  When
   T=1, the number represents the static table index; when T=0, the
   number is the relative index of the entry in the dynamic table.

   Only the field name is taken from the dynamic table entry; the field
   value is encoded as an 8-bit prefix string literal; see
   Section 4.1.2.
-/

/- RFC 9204 §7.1.3, verbatim:

   Implementations can also choose to protect sensitive fields by not
   compressing them and instead encoding their value as literals.

   Refusing to insert a field line into the dynamic table is only
   effective if doing so is avoided on all hops.  The never-indexed
   literal bit (see Section 4.5.4) can be used to signal to
   intermediaries that a particular value was intentionally sent as a
   literal.

   An intermediary MUST NOT re-encode a value that uses a literal
   representation with the 'N' bit set with another representation that
   would index it.  If QPACK is used for re-encoding, a literal
   representation with the 'N' bit set MUST be used.  If HPACK is used
   for re-encoding, the never-indexed literal representation (see
   Section 6.2.3 of [RFC7541]) MUST be used.

   The choice to mark that a field value should never be indexed depends
   on several factors.  Since QPACK does not protect against guessing an
   entire field value, short or low-entropy values are more readily
   recovered by an adversary.  Therefore, an encoder might choose not to
   index values with low entropy.

   An encoder might also choose not to index values for fields that are
   considered to be highly valuable or sensitive to recovery, such as
   the Cookie or Authorization header fields.

   On the contrary, an encoder might prefer indexing values for fields
   that have little or no value if they were exposed.  For instance, a
   User-Agent header field does not commonly vary between requests and
   is sent to any server.  In that case, confirmation that a particular
   User-Agent value has been used provides little value.

   Note that these criteria for deciding to use a never-indexed literal
   representation will evolve over time as new attacks are discovered.
-/

/-- A field line: name, value, and whether it was (or must be) carried as a
literal with the N bit set (Sections 4.5.4, 7.1.3). -/
structure FieldLine where
  name : Bytes
  value : Bytes
  neverIndex : Bool := false
  deriving DecidableEq, Repr

/- RFC 9204 §3.2.5, verbatim:

   Relative indices begin at zero and increase in the opposite direction
   from the absolute index.  Determining which entry has a relative
   index of 0 depends on the context of the reference.

   In encoder instructions (Section 4.3), a relative index of 0 refers
   to the most recently inserted value in the dynamic table.  Note that
   this means the entry referenced by a given relative index will change
   while interpreting instructions on the encoder stream.

         +-----+---------------+-------+
         | n-1 |      ...      |   d   |  Absolute Index
         + - - +---------------+ - - - +
         |  0  |      ...      | n-d-1 |  Relative Index
         +-----+---------------+-------+
         ^                             |
         |                             V
   Insertion Point               Dropping Point

   n = count of entries inserted
   d = count of entries dropped

         Figure 2: Example Dynamic Table Indexing - Encoder Stream

   Unlike in encoder instructions, relative indices in field line
   representations are relative to the Base at the beginning of the
   encoded field section; see Section 4.5.1.  This ensures that
   references are stable even if encoded field sections and dynamic
   table updates are processed out of order.

   In a field line representation, a relative index of 0 refers to the
   entry with absolute index equal to Base - 1.

                  Base
                   |
                   V
       +-----+-----+-----+-----+-------+
       | n-1 | n-2 | n-3 | ... |   d   |  Absolute Index
       +-----+-----+  -  +-----+   -   +
                   |  0  | ... | n-d-3 |  Relative Index
                   +-----+-----+-------+

   n = count of entries inserted
   d = count of entries dropped
   In this example, Base = n - 2

        Figure 3: Example Dynamic Table Indexing - Relative Index in
                               Representation
-/

/- RFC 9204 §3.2.6, verbatim:

   Post-Base indices are used in field line representations for entries
   with absolute indices greater than or equal to Base, starting at 0
   for the entry with absolute index equal to Base and increasing in the
   same direction as the absolute index.

   Post-Base indices allow an encoder to process a field section in a
   single pass and include references to entries added while processing
   this (or other) field sections.

                  Base
                   |
                   V
       +-----+-----+-----+-----+-----+
       | n-1 | n-2 | n-3 | ... |  d  |  Absolute Index
       +-----+-----+-----+-----+-----+
       |  1  |  0  |                    Post-Base Index
       +-----+-----+

   n = count of entries inserted
   d = count of entries dropped
   In this example, Base = n - 2

       Figure 4: Example Dynamic Table Indexing - Post-Base Index in
                               Representation
-/

/-- A table reference inside an encoded field section: a static index, a
relative index (Section 3.2.5, relative to the Base: 0 is absolute index
Base - 1), or a post-Base index (Section 3.2.6: 0 is absolute index Base). -/
inductive FieldRef where
  | static (index : Nat)
  | relative (index : Nat)
  | postBase (index : Nat)
  deriving DecidableEq, Repr

inductive Rep where
  /-- Section 4.5.2 (`1 T` + index (6+)) for static and relative references;
  Section 4.5.3 (`0001` + index (4+)) for post-Base ones. -/
  | indexed (ref : FieldRef)
  /-- Section 4.5.4 (`01 N T` + name index (4+)) for static and relative
  references; Section 4.5.5 (`0000 N` + name index (3+)) for post-Base ones.
  The value is an 8-bit prefix string literal. -/
  | literalRef (never : Bool) (ref : FieldRef) (value : Bytes)
  /-- Section 4.5.6: `001 N` + name (4-bit prefix string literal), then the
  value (8-bit prefix string literal). -/
  | literal (never : Bool) (name value : Bytes)
  deriving DecidableEq, Repr

def bit (b : Bool) (w : Nat) : Nat := if b then w else 0

/- RFC 9204 §4.5, verbatim:

   An encoded field section consists of a prefix and a possibly empty
   sequence of representations defined in this section.  Each
   representation corresponds to a single field line.  These
   representations reference the static table or the dynamic table in a
   particular state, but they do not modify that state.

   Encoded field sections are carried in frames on streams defined by
   the enclosing protocol.
-/

/-- Sections 4.1 and 4.5: a representation with shortest integers and either
Huffman choice. `RepOctets` describes every permitted form. -/
def Rep.encode : Rep → Bool → Bool → Bytes
  | .indexed (.static i), _, _ => intEncode 6 0xC0 i
  | .indexed (.relative i), _, _ => intEncode 6 0x80 i
  | .indexed (.postBase i), _, _ => intEncode 4 0x10 i
  | .literalRef n (.static i) v, h, _ => intEncode 4 (0x40 + bit n 0x20 + 0x10) i ++ strEncode 8 0 h v
  | .literalRef n (.relative i) v, h, _ => intEncode 4 (0x40 + bit n 0x20) i ++ strEncode 8 0 h v
  | .literalRef n (.postBase i) v, h, _ => intEncode 3 (bit n 0x08) i ++ strEncode 8 0 h v
  | .literal n name v, h1, h2 => strEncode 4 (0x20 + bit n 0x10) h1 name ++ strEncode 8 0 h2 v

/-- Decoding one representation. Every first octet starts one: `1`
indexed, `01` literal with name reference, `001` literal with literal name,
`0001` indexed post-Base, `0000` literal with post-Base name reference. -/
def parseRep (lim : Limits) : Bytes → Except Fail (Rep × Bytes)
  | [] => .error .truncated
  | b :: bs =>
    let x := b.toNat
    if x ≥ 0x80 then
      match readInt lim .fieldIndex 6 b bs with
      | .error e => .error e
      | .ok (i, r) =>
        .ok (.indexed (if (x / 0x40) % 2 == 1 then .static i else .relative i), r)
    else if x ≥ 0x40 then
      match readInt lim .fieldIndex 4 b bs with
      | .error e => .error e
      | .ok (i, r) =>
        match readStr8 lim r with
        | .error e => .error e
        | .ok (v, r) =>
          let ref := if (x / 0x10) % 2 == 1 then FieldRef.static i else FieldRef.relative i
          .ok (.literalRef ((x / 0x20) % 2 == 1) ref v, r)
    else if x ≥ 0x20 then
      match readStr lim 4 b bs with
      | .error e => .error e
      | .ok (n, r) =>
        match readStr8 lim r with
        | .error e => .error e
        | .ok (v, r) => .ok (.literal ((x / 0x10) % 2 == 1) n v, r)
    else if x ≥ 0x10 then
      match readInt lim .fieldIndex 4 b bs with
      | .error e => .error e
      | .ok (i, r) => .ok (.indexed (.postBase i), r)
    else
      match readInt lim .fieldIndex 3 b bs with
      | .error e => .error e
      | .ok (i, r) =>
        match readStr8 lim r with
        | .error e => .error e
        | .ok (v, r) => .ok (.literalRef ((x / 0x08) % 2 == 1) (.postBase i) v, r)


end Qpack

end
