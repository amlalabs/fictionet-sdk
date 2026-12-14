module

public import Qpack.Spec.ProtoSpec.Instructions

section

@[expose] public section

namespace Qpack

/-! ## Encoded field section prefix (Section 4.5.1) -/

/- RFC 9204 §4.5.1.1, verbatim:

   The decoder can reconstruct the Required Insert Count using an
   algorithm such as the following.  If the decoder encounters a value
   of EncodedInsertCount that could not have been produced by a
   conformant encoder, it MUST treat this as a connection error of type
   QPACK_DECOMPRESSION_FAILED.
-/

/- RFC 9204 §3.2.3, verbatim:

   To bound the memory requirements of the decoder, the decoder limits
   the maximum value the encoder is permitted to set for the dynamic
   table capacity.  In HTTP/3, this limit is determined by the value of
   SETTINGS_QPACK_MAX_TABLE_CAPACITY sent by the decoder; see Section 5.
   The encoder MUST NOT set a dynamic table capacity that exceeds this
   maximum, but it can choose to use a lower dynamic table capacity; see
   Section 4.3.1.

   For clients using 0-RTT data in HTTP/3, the server's maximum table
   capacity is the remembered value of the setting or zero if the value
   was not previously sent.  When the client's 0-RTT value of the
   SETTING is zero, the server MAY set it to a non-zero value in its
   SETTINGS frame.  If the remembered value is non-zero, the server MUST
   send the same non-zero value in its SETTINGS frame.  If it specifies
   any other value, or omits SETTINGS_QPACK_MAX_TABLE_CAPACITY from
   SETTINGS, the encoder must treat this as a connection error of type
   QPACK_DECODER_STREAM_ERROR.

   For clients not using 0-RTT data (whether 0-RTT is not attempted or
   is rejected) and for all HTTP/3 servers, the maximum table capacity
   is 0 until the encoder processes a SETTINGS frame with a non-zero
   value of SETTINGS_QPACK_MAX_TABLE_CAPACITY.

   When the maximum table capacity is zero, the encoder MUST NOT insert
   entries into the dynamic table and MUST NOT send any encoder
   instructions on the encoder stream.
-/

/-- Section 4.5.1.1: MaxEntries = floor(MaxTableCapacity / 32), where
MaxTableCapacity is the decoder's maximum (Section 3.2.3). -/
def maxEntries (maxTableCapacity : Nat) : Nat := maxTableCapacity / 32

/- RFC 9204 §4.5.1.1, verbatim:

   The decoder can reconstruct the Required Insert Count using an
   algorithm such as the following.  If the decoder encounters a value
   of EncodedInsertCount that could not have been produced by a
   conformant encoder, it MUST treat this as a connection error of type
   QPACK_DECOMPRESSION_FAILED.
-/

/-- Section 4.5.1.1, encoder: EncInsertCount = 0 if ReqInsertCount = 0, else
(ReqInsertCount mod (2 * MaxEntries)) + 1. -/
def encodeRequiredInsertCount (maxTableCapacity ric : Nat) : Nat :=
  if ric = 0 then 0 else ric % (2 * maxEntries maxTableCapacity) + 1

/- RFC 9204 §4.5.1.1, verbatim:

   The decoder can reconstruct the Required Insert Count using an
   algorithm such as the following.  If the decoder encounters a value
   of EncodedInsertCount that could not have been produced by a
   conformant encoder, it MUST treat this as a connection error of type
   QPACK_DECOMPRESSION_FAILED.
-/

/-- Section 4.5.1.1, decoder: the RFC's reconstruction algorithm, line for
line. `totalInserts` is the decoder's insert count. `none` is a value "that
could not have been produced by a conformant encoder", a connection error of
type QPACK_DECOMPRESSION_FAILED. -/
def decodeRequiredInsertCount (maxTableCapacity totalInserts enc : Nat) : Option Nat :=
  let me := maxEntries maxTableCapacity
  let fullRange := 2 * me
  if enc = 0 then some 0
  else if enc > fullRange then none
  else
    let maxValue := totalInserts + me
    let maxWrapped := (maxValue / fullRange) * fullRange
    let ric := maxWrapped + enc - 1
    let ric? : Option Nat :=
      if ric > maxValue then
        (if ric ≤ fullRange then none else some (ric - fullRange))
      else some ric
    match ric? with
    | none => none
    | some r => if r = 0 then none else some r

/- RFC 9204 §4.5.1.2, verbatim:

   The value of Base MUST NOT be negative.  Though the protocol might
   operate correctly with a negative Base using post-Base indexing, it
   is unnecessary and inefficient.  An endpoint MUST treat a field block
   with a Sign bit of 1 as invalid if the value of Required Insert Count
   is less than or equal to the value of Delta Base.
-/

/-- Section 4.5.1.2, decoder: Sign 0 gives Base = RIC + DeltaBase; Sign 1 gives
Base = RIC - DeltaBase - 1, and is invalid when RIC ≤ DeltaBase (Base MUST
NOT be negative). -/
def decodeBase (ric : Nat) (sign : Bool) (delta : Nat) : Option Nat :=
  if sign then (if ric ≤ delta then none else some (ric - delta - 1)) else some (ric + delta)

/- RFC 9204 §4.5.1, verbatim:

   Each encoded field section is prefixed with two integers.  The
   Required Insert Count is encoded as an integer with an 8-bit prefix
   using the encoding described in Section 4.5.1.1.  The Base is encoded
   as a Sign bit ('S') and a Delta Base value with a 7-bit prefix; see
   Section 4.5.1.2.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   |   Required Insert Count (8+)  |
   +---+---------------------------+
   | S |      Delta Base (7+)      |
   +---+---------------------------+
   |      Encoded Field Lines    ...
   +-------------------------------+

                      Figure 12: Encoded Field Section
-/

/-- Section 4.5.1, encoder: Required Insert Count (8+), then Sign and Delta
Base (7+). Sign is 0 exactly when Base ≥ RIC. -/
def encodePrefix (maxTableCapacity ric base : Nat) : Bytes :=
  intEncode 8 0 (encodeRequiredInsertCount maxTableCapacity ric) ++
    (if ric ≤ base then intEncode 7 0x00 (base - ric) else intEncode 7 0x80 (ric - base - 1))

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

/- RFC 7541 §5.1, verbatim:

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

/-- Sections 4.1 and 4.3: all complete wire encodings of one instruction.
Existence of finite sufficient limits removes implementation resource
policy, not syntax: every byte must parse to exactly this instruction.
In particular, RFC 7541 Section 5.1 permits extra zero continuation groups. -/
def EncoderInstrOctets (i : EncoderInstr) (bytes : Bytes) : Prop :=
  ∃ lim, parseEncoderInstr lim bytes = .ok (i, [])

/- RFC 9204 §4.4, verbatim:

   A decoder sends decoder instructions on the decoder stream to inform
   the encoder about the processing of field sections and table updates
   to ensure consistency of the dynamic table.
-/

/-- Sections 4.1 and 4.4: all complete wire encodings of decoder feedback. -/
def DecoderInstrOctets (i : DecoderInstr) (bytes : Bytes) : Prop :=
  ∃ lim, parseDecoderInstr lim bytes = .ok (i, [])

/- RFC 9204 §4.2, verbatim:

   QPACK defines two unidirectional stream types:

   *  An encoder stream is a unidirectional stream of type 0x02.  It
      carries an unframed sequence of encoder instructions from encoder
      to decoder.

   *  A decoder stream is a unidirectional stream of type 0x03.  It
      carries an unframed sequence of decoder instructions from decoder
      to encoder.

   HTTP/3 endpoints contain a QPACK encoder and decoder.  Each endpoint
   MUST initiate, at most, one encoder stream and, at most, one decoder
   stream.  Receipt of a second instance of either stream type MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.

   The sender MUST NOT close either of these streams, and the receiver
   MUST NOT request that the sender close either of these streams.
   Closure of either unidirectional stream type MUST be treated as a
   connection error of type H3_CLOSED_CRITICAL_STREAM.

   An endpoint MAY avoid creating an encoder stream if it will not be
   used (for example, if its encoder does not wish to use the dynamic
   table or if the maximum size of the dynamic table permitted by the
   peer is zero).

   An endpoint MAY avoid creating a decoder stream if its decoder sets
   the maximum capacity of the dynamic table to zero.

   An endpoint MUST allow its peer to create an encoder stream and a
   decoder stream even if the connection's settings prevent their use.
-/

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

/-- Sections 4.2 and 4.3: an unframed, ordered sequence of instructions,
including every permitted integer and Huffman choice. -/
inductive EncoderStreamOctets : List EncoderInstr → Bytes → Prop where
  | nil : EncoderStreamOctets [] []
  | cons : EncoderInstrOctets i bytes → EncoderStreamOctets is rest →
      EncoderStreamOctets (i :: is) (bytes ++ rest)

/- RFC 9204 §2.1.2, verbatim:

   Because QUIC does not guarantee order between data on different
   streams, a decoder might encounter a representation that references a
   dynamic table entry that it has not yet received.

   Each encoded field section contains a Required Insert Count
   (Section 4.5.1), the lowest possible value for the Insert Count with
   which the field section can be decoded.  For a field section encoded
   using references to the dynamic table, the Required Insert Count is
   one larger than the largest absolute index of all referenced dynamic
   table entries.  For a field section encoded with no references to the
   dynamic table, the Required Insert Count is zero.

   When the decoder receives an encoded field section with a Required
   Insert Count greater than its own Insert Count, the stream cannot be
   processed immediately and is considered "blocked"; see Section 2.2.1.

   The decoder specifies an upper bound on the number of streams that
   can be blocked using the SETTINGS_QPACK_BLOCKED_STREAMS setting; see
   Section 5.  An encoder MUST limit the number of streams that could
   become blocked to the value of SETTINGS_QPACK_BLOCKED_STREAMS at all
   times.  If a decoder encounters more blocked streams than it promised
   to support, it MUST treat this as a connection error of type
   QPACK_DECOMPRESSION_FAILED.

   Note that the decoder might not become blocked on every stream that
   risks becoming blocked.

   An encoder can decide whether to risk having a stream become blocked.
   If permitted by the value of SETTINGS_QPACK_BLOCKED_STREAMS,
   compression efficiency can often be improved by referencing dynamic
   table entries that are still in transit, but if there is loss or
   reordering, the stream can become blocked at the decoder.  An encoder
   can avoid the risk of blocking by only referencing dynamic table
   entries that have been acknowledged, but this could mean using
   literals.  Since literals make the encoded field section larger, this
   can result in the encoder becoming blocked on congestion or flow-
   control limits.
-/

/-- Section 2.1.2: the Required Insert Count of a section is one more than
the largest absolute index it references, or zero with no dynamic
references. -/
def requiredInsertCount (refs : List Nat) : Nat := refs.foldl (fun m a => max m (a + 1)) 0

/- RFC 9204 §4.5.2, verbatim:

   An indexed field line representation identifies an entry in the
   static table or an entry in the dynamic table with an absolute index
   less than the value of the Base.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 1 | T |      Index (6+)       |
   +---+---+-----------------------+

                       Figure 13: Indexed Field Line

   This representation starts with the '1' 1-bit pattern, followed by
   the 'T' bit, indicating whether the reference is into the static or
   dynamic table.  The 6-bit prefix integer (Section 4.1.1) that follows
   is used to locate the table entry for the field line.  When T=1, the
   number represents the static table index; when T=0, the number is the
   relative index of the entry in the dynamic table.
-/

/-- Sections 4.1 and 4.5.2 through 4.5.6: exactly one representation, with
either Huffman choice and any permitted prefixed integer encoding. -/
def RepOctets (rep : Rep) (bytes : Bytes) : Prop :=
  ∃ lim, parseRep lim bytes = .ok (rep, [])

/- RFC 9204 §4.5.1, verbatim:

   Each encoded field section is prefixed with two integers.  The
   Required Insert Count is encoded as an integer with an 8-bit prefix
   using the encoding described in Section 4.5.1.1.  The Base is encoded
   as a Sign bit ('S') and a Delta Base value with a 7-bit prefix; see
   Section 4.5.1.2.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   |   Required Insert Count (8+)  |
   +---+---------------------------+
   | S |      Delta Base (7+)      |
   +---+---------------------------+
   |      Encoded Field Lines    ...
   +-------------------------------+

                      Figure 12: Encoded Field Section
-/

/-- Section 4.5.1: the complete prefix, including nonminimal integers.
The first integer must encode the actual Required Insert Count; the sign
and second integer must yield the chosen nonnegative Base. -/
def PrefixOctets (maxTableCapacity ric base : Nat) (bytes : Bytes) : Prop :=
  ∃ lim b0 r0 enc r1 b1 r2 delta,
    bytes = b0 :: r0 ∧
    readInt lim .requiredInsertCount 8 b0 r0 = .ok (enc, r1) ∧
    enc = encodeRequiredInsertCount maxTableCapacity ric ∧
    r1 = b1 :: r2 ∧
    readInt lim .deltaBase 7 b1 r2 = .ok (delta, []) ∧
    decodeBase ric (b1.toNat ≥ 0x80) delta = some base

/-! ## Checks against the RFC's own examples -/

/-- Limits at the RFC's floors, used by the examples below. -/
def floorLimits : Limits where
  maxValue := fun _ => 2 ^ 62 - 1
  maxOctets := fun _ => 9
  maxStringLength := 4096
  value_floor := fun _ => Nat.le_refl _
  octets_floor := fun _ => Nat.le_refl _

/-! ## Encoded field sections (Section 4.5)

An encoded field section is the payload of an HTTP/3 HEADERS frame, or of a
PUSH_PROMISE frame after its Push ID (RFC 9114 Sections 7.2.2 and 7.2.5). On
the wire it is the prefix of Section 4.5.1 followed by field line
representations (Sections 4.5.2 to 4.5.6) until the section's octets end.
`readPrefix`, `readReps` and `readSection` read those octets without a table:
the prefix's encoded Required Insert Count, Sign bit and Delta Base as
written, and the representations in order. Reconstructing the Required Insert
Count and Base (Sections 4.5.1.1, 4.5.1.2) needs the decoder's state and is
`decodeSection`'s, in `QpackDecodeSpec.State`. -/

/- RFC 9114 §7.2.2, verbatim:

   The HEADERS frame (type=0x01) is used to carry an HTTP field section
   that is encoded using QPACK.  See [QPACK] for more details.

   HEADERS Frame {
     Type (i) = 0x01,
     Length (i),
     Encoded Field Section (..),
   }

                          Figure 5: HEADERS Frame

   HEADERS frames can only be sent on request streams or push streams.
   If a HEADERS frame is received on a control stream, the recipient
   MUST respond with a connection error of type H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.5, verbatim:

   The PUSH_PROMISE frame (type=0x05) is used to carry a promised
   request header section from server to client on a request stream.

   PUSH_PROMISE Frame {
     Type (i) = 0x05,
     Length (i),
     Push ID (i),
     Encoded Field Section (..),
   }

                        Figure 8: PUSH_PROMISE Frame

   The payload consists of:

   Push ID:  A variable-length integer that identifies the server push
      operation.  A push ID is used in push stream headers (Section 4.6)
      and CANCEL_PUSH frames.

   Encoded Field Section:  QPACK-encoded request header fields for the
      promised response.  See [QPACK] for more details.

   A server MUST NOT use a push ID that is larger than the client has
   provided in a MAX_PUSH_ID frame (Section 7.2.7).  A client MUST treat
   receipt of a PUSH_PROMISE frame that contains a larger push ID than
   the client has advertised as a connection error of H3_ID_ERROR.

   A server MAY use the same push ID in multiple PUSH_PROMISE frames.
   If so, the decompressed request header sets MUST contain the same
   fields in the same order, and both the name and the value in each
   field MUST be exact matches.  Clients SHOULD compare the request
   header sections for resources promised multiple times.  If a client
   receives a push ID that has already been promised and detects a
   mismatch, it MUST respond with a connection error of type
   H3_GENERAL_PROTOCOL_ERROR.  If the decompressed field sections match
   exactly, the client SHOULD associate the pushed content with each
   stream on which a PUSH_PROMISE frame was received.

   Allowing duplicate references to the same push ID is primarily to
   reduce duplication caused by concurrent requests.  A server SHOULD
   avoid reusing a push ID over a long period.  Clients are likely to
   consume server push responses and not retain them for reuse over
   time.  Clients that see a PUSH_PROMISE frame that uses a push ID that
   they have already consumed and discarded are forced to ignore the
   promise.

   If a PUSH_PROMISE frame is received on the control stream, the client
   MUST respond with a connection error of type H3_FRAME_UNEXPECTED.

   A client MUST NOT send a PUSH_PROMISE frame.  A server MUST treat the
   receipt of a PUSH_PROMISE frame as a connection error of type
   H3_FRAME_UNEXPECTED.

   See Section 4.6 for a description of the overall server push
   mechanism.
-/

/- RFC 9204 §4.5.1, verbatim:

   Each encoded field section is prefixed with two integers.  The
   Required Insert Count is encoded as an integer with an 8-bit prefix
   using the encoding described in Section 4.5.1.1.  The Base is encoded
   as a Sign bit ('S') and a Delta Base value with a 7-bit prefix; see
   Section 4.5.1.2.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   |   Required Insert Count (8+)  |
   +---+---------------------------+
   | S |      Delta Base (7+)      |
   +---+---------------------------+
   |      Encoded Field Lines    ...
   +-------------------------------+

                      Figure 12: Encoded Field Section
-/

/-- The fields of an encoded field section prefix as read from the wire
(Section 4.5.1): the encoded Required Insert Count, the Sign bit and Delta
Base. -/
structure Prefix where
  encodedRequired : Nat
  sign : Bool
  delta : Nat
  deriving DecidableEq, Repr

/- RFC 9204 §4.5.1, verbatim:

   Each encoded field section is prefixed with two integers.  The
   Required Insert Count is encoded as an integer with an 8-bit prefix
   using the encoding described in Section 4.5.1.1.  The Base is encoded
   as a Sign bit ('S') and a Delta Base value with a 7-bit prefix; see
   Section 4.5.1.2.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   |   Required Insert Count (8+)  |
   +---+---------------------------+
   | S |      Delta Base (7+)      |
   +---+---------------------------+
   |      Encoded Field Lines    ...
   +-------------------------------+

                      Figure 12: Encoded Field Section
-/

/-- Section 4.5.1: reading the prefix, Required Insert Count (8+) then Sign
and Delta Base (7+). The same reads `PrefixOctets` states. -/
def readPrefix (lim : Limits) : Bytes → Except Fail (Prefix × Bytes)
  | [] => .error .truncated
  | b0 :: r0 =>
    match readInt lim .requiredInsertCount 8 b0 r0 with
    | .error e => .error e
    | .ok (enc, r1) =>
      match r1 with
      | [] => .error .truncated
      | b1 :: r2 =>
        match readInt lim .deltaBase 7 b1 r2 with
        | .error e => .error e
        | .ok (delta, r) => .ok (⟨enc, b1.toNat ≥ 0x80, delta⟩, r)

/- RFC 9204 §4.5, verbatim:

   An encoded field section consists of a prefix and a possibly empty
   sequence of representations defined in this section.  Each
   representation corresponds to a single field line.  These
   representations reference the static table or the dynamic table in a
   particular state, but they do not modify that state.

   Encoded field sections are carried in frames on streams defined by
   the enclosing protocol.
-/

/-- Section 4.5: representations until the section's octets are used up.
Each takes at least one octet, so the octet count is enough fuel. -/
def readRepsAux (lim : Limits) : Nat → Bytes → Except Fail (List Rep)
  | _, [] => .ok []
  | 0, _ :: _ => .error .truncated
  | f + 1, b :: bs =>
    match parseRep lim (b :: bs) with
    | .error e => .error e
    | .ok (r, rest) =>
      match readRepsAux lim f rest with
      | .error e => .error e
      | .ok rs => .ok (r :: rs)

/-- See `readRepsAux`. -/
def readReps (lim : Limits) (bs : Bytes) : Except Fail (List Rep) :=
  readRepsAux lim bs.length bs

/- RFC 9204 §4.5.1, verbatim:

   Each encoded field section is prefixed with two integers.  The
   Required Insert Count is encoded as an integer with an 8-bit prefix
   using the encoding described in Section 4.5.1.1.  The Base is encoded
   as a Sign bit ('S') and a Delta Base value with a 7-bit prefix; see
   Section 4.5.1.2.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   |   Required Insert Count (8+)  |
   +---+---------------------------+
   | S |      Delta Base (7+)      |
   +---+---------------------------+
   |      Encoded Field Lines    ...
   +-------------------------------+

                      Figure 12: Encoded Field Section
-/

/- RFC 9204 §4.5.6, verbatim:

   The literal field line with literal name representation encodes a
   field name and a field value as string literals.

        0   1   2   3   4   5   6   7
      +---+---+---+---+---+---+---+---+
      | 0 | 0 | 1 | N | H |NameLen(3+)|
      +---+---+---+---+---+-----------+
      |  Name String (Length bytes)   |
      +---+---------------------------+
      | H |     Value Length (7+)     |
      +---+---------------------------+
      |  Value String (Length bytes)  |
      +-------------------------------+

              Figure 17: Literal Field Line with Literal Name

   This representation starts with the '001' 3-bit pattern.  The fourth
   bit is the 'N' bit as described in Section 4.5.4.  The name follows,
   represented as a 4-bit prefix string literal, then the value,
   represented as an 8-bit prefix string literal; see Section 4.1.2.
-/

/-- Sections 4.5.1 to 4.5.6: one complete encoded field section, read into
its prefix fields and its representations in order. A section that ends
inside a representation is `truncated`: the frame carrying it is complete. -/
def readSection (lim : Limits) (bs : Bytes) : Except Fail (Prefix × List Rep) :=
  match readPrefix lim bs with
  | .error e => .error e
  | .ok (p, rest) =>
    match readReps lim rest with
    | .error e => .error e
    | .ok reps => .ok (p, reps)

/- RFC 9204 §4.5, verbatim:

   An encoded field section consists of a prefix and a possibly empty
   sequence of representations defined in this section.  Each
   representation corresponds to a single field line.  These
   representations reference the static table or the dynamic table in a
   particular state, but they do not modify that state.

   Encoded field sections are carried in frames on streams defined by
   the enclosing protocol.
-/

/-- Section 4.5: an ordered sequence of representations, each with any
permitted encoding. -/
inductive RepsOctets : List Rep → Bytes → Prop where
  | nil : RepsOctets [] []
  | cons : RepOctets r bytes → RepsOctets rs rest → RepsOctets (r :: rs) (bytes ++ rest)

/- RFC 9204 §4.5, verbatim:

   An encoded field section consists of a prefix and a possibly empty
   sequence of representations defined in this section.  Each
   representation corresponds to a single field line.  These
   representations reference the static table or the dynamic table in a
   particular state, but they do not modify that state.

   Encoded field sections are carried in frames on streams defined by
   the enclosing protocol.
-/

/-- Section 4.5: an encoded field section for the decoder's maximum table
capacity, Required Insert Count `ric` and Base `base`: the prefix, then the
representations in order. -/
def SectionOctets (maxTableCapacity ric base : Nat) (reps : List Rep) (bytes : Bytes) : Prop :=
  ∃ p rs, PrefixOctets maxTableCapacity ric base p ∧ RepsOctets reps rs ∧ bytes = p ++ rs

end Qpack

end
