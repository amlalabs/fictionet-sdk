module

public import Qpack.Spec.DecodeTable

section

@[expose] public section

/-! Stateful rules and their RFC checks, using the protocol wire definitions. -/

namespace Qpack

/- RFC 9204 §3.2.2, verbatim:

   A new entry can reference an entry in the dynamic table that will be
   evicted when adding this new entry into the dynamic table.
   Implementations are cautioned to avoid deleting the referenced name
   or value if the referenced entry is evicted from the dynamic table
   prior to inserting the new entry.
-/

/-- The entry an insert instruction adds, resolving its name reference
against the table before any eviction (Section 3.2.2: "A new entry can
reference an entry in the dynamic table that will be evicted when adding this
new entry"). `none`: the static index is invalid (Section 3.1) or the
relative index names no entry in the table (Section 2.2.3). -/
def insertedEntry (t : DynTable) : EncoderInstr → Option Entry
  | .setCapacity _ => none
  | .insertNameRef (.static i) v => (staticEntry i).map fun e => ⟨e.name, v⟩
  | .insertNameRef (.dynamic r) v => (t.getRel r).map fun e => ⟨e.name, v⟩
  | .insertLiteral n v => some ⟨n, v⟩
  | .duplicate r => t.getRel r

/- RFC 9204 §3.2.2, verbatim:

   Before a new entry is added to the dynamic table, entries are evicted
   from the end of the dynamic table until the size of the dynamic table
   is less than or equal to (table capacity - size of new entry).  The
   encoder MUST NOT cause a dynamic table entry to be evicted unless
   that entry is evictable; see Section 2.1.1.  The new entry is then
   added to the table.  It is an error if the encoder attempts to add an
   entry that is larger than the dynamic table capacity; the decoder
   MUST treat this as a connection error of type
   QPACK_ENCODER_STREAM_ERROR.
-/

/- RFC 9204 §3.2.3, verbatim:

   When the maximum table capacity is zero, the encoder MUST NOT insert
   entries into the dynamic table and MUST NOT send any encoder
   instructions on the encoder stream.
-/

/- RFC 9204 §4.3.1, verbatim:

   The new capacity MUST be lower than or equal to the limit described
   in Section 3.2.3.  In HTTP/3, this limit is the value of the
   SETTINGS_QPACK_MAX_TABLE_CAPACITY parameter (Section 5) received from
   the decoder.  The decoder MUST treat a new dynamic table capacity
   value that exceeds this limit as a connection error of type
   QPACK_ENCODER_STREAM_ERROR.
-/

/-- Decoder side, Sections 3.2.2, 3.2.3, 4.3: the effect of one encoder
instruction on the decoder's table, where `maxCapacity` is the
SETTINGS_QPACK_MAX_TABLE_CAPACITY the decoder sent. `none` is a connection
error of type QPACK_ENCODER_STREAM_ERROR, raised for: a capacity above
`maxCapacity` (4.3.1); an invalid static index (3.1); a reference to an
evicted or never-inserted entry (2.2.3); an entry larger than the capacity
(3.2.2). Duplicate entries are not an error (3.2).

Section 3.2.3 forbids the encoder to send any encoder instruction while the
maximum table capacity is zero (`EncoderMaySend`); it gives the decoder no
error for that case beyond the ones above. Under a zero maximum the table's
capacity stays zero, so every insert or duplicate is already one of these
errors (an entry larger than the capacity, or a reference to no entry), and a
Set Dynamic Table Capacity of zero does not exceed the limit (4.3.1). -/
def applyEncoderInstr (maxCapacity : Nat) (t : DynTable) (i : EncoderInstr) : Option DynTable :=
  match i with
  | .setCapacity c => if c ≤ maxCapacity then some (t.setCapacity c) else none
  | _ =>
    match insertedEntry t i with
    | none => none
    | some e => if e.size ≤ t.capacity then some (t.insert e) else none

def encoderStreamError : QpackError := ⟨.encoderStreamError, .connection⟩

/-- The decoder reading its peer's encoder stream. `ok t done pending`: all
complete instructions so far are applied, giving table `t`; `pending` is an
incomplete instruction still waiting for octets. -/
inductive EncoderStreamResult where
  | ok (table : DynTable) (applied : List EncoderInstr) (pending : Bytes)
  | error (e : QpackError)
  deriving DecidableEq, Repr

/- RFC 9204 §7.4, verbatim:

   If an implementation encounters a value larger than it is able to
   decode, this MUST be treated as a stream error of type
   QPACK_DECOMPRESSION_FAILED if on a request stream or a connection
   error of the appropriate type if on the encoder or decoder stream.
-/

/-- Sections 4.3, 7.4: instructions are decoded and applied in order. Input
that ends inside an instruction waits for more; an integer or string past the
limits, bad Huffman data, or a failed `applyEncoderInstr` is a connection
error of type QPACK_ENCODER_STREAM_ERROR (Section 7.4: "a connection error of
the appropriate type if on the encoder or decoder stream"). -/
def processEncoderStream (lim : Limits) (maxCapacity : Nat) (t : DynTable) (bytes : Bytes) :
    EncoderStreamResult :=
  go (bytes.length + 1) t [] bytes
where
  go : Nat → DynTable → List EncoderInstr → Bytes → EncoderStreamResult
    | 0, t, done, rest => .ok t done.reverse rest
    | f + 1, t, done, rest =>
      if rest.isEmpty then .ok t done.reverse rest else
      match parseEncoderInstr lim rest with
      | .error .truncated => .ok t done.reverse rest
      | .error _ => .error encoderStreamError
      | .ok (i, rest') =>
        match applyEncoderInstr maxCapacity t i with
        | none => .error encoderStreamError
        | some t' => go f t' (i :: done) rest'


/-! ## Decoder state and field section decoding (Sections 2.2, 4.5) -/

/- RFC 9204 §2.2.1, verbatim:

   When processing encoded field sections, the decoder expects the
   Required Insert Count to equal the lowest possible value for the
   Insert Count with which the field section can be decoded, as
   prescribed in Section 2.1.2.  If it encounters a Required Insert
   Count smaller than expected, it MUST treat this as a connection error
   of type QPACK_DECOMPRESSION_FAILED; see Section 2.2.3.  If it
   encounters a Required Insert Count larger than expected, it MAY treat
   this as a connection error of type QPACK_DECOMPRESSION_FAILED.
-/

/-- Section 2.2.1, MAY: whether this decoder treats a Required Insert Count
larger than needed as a connection error of type QPACK_DECOMPRESSION_FAILED. -/
structure DecoderPolicy where
  rejectExcessRequiredInsertCount : Bool

/- RFC 9204 §2.2.1, verbatim:

   Upon receipt of an encoded field section, the decoder examines the
   Required Insert Count.  When the Required Insert Count is less than
   or equal to the decoder's Insert Count, the field section can be
   processed immediately.  Otherwise, the stream on which the field
   section was received becomes blocked.

   While blocked, encoded field section data SHOULD remain in the
   blocked stream's flow-control window.  This data is unusable until
   the stream becomes unblocked, and releasing the flow control
   prematurely makes the decoder vulnerable to memory exhaustion
   attacks.  A stream becomes unblocked when the Insert Count becomes
   greater than or equal to the Required Insert Count for all encoded
   field sections the decoder has started reading from the stream.

   When processing encoded field sections, the decoder expects the
   Required Insert Count to equal the lowest possible value for the
   Insert Count with which the field section can be decoded, as
   prescribed in Section 2.1.2.  If it encounters a Required Insert
   Count smaller than expected, it MUST treat this as a connection error
   of type QPACK_DECOMPRESSION_FAILED; see Section 2.2.3.  If it
   encounters a Required Insert Count larger than expected, it MAY treat
   this as a connection error of type QPACK_DECOMPRESSION_FAILED.
-/

/-- A field section the decoder has started reading on a blocked stream
(Section 2.2.1): its stream, its Required Insert Count and Base from the
prefix, and the octets of its representations, kept until the stream becomes
unblocked. -/
structure BlockedSection where
  streamId : Nat
  ric : Nat
  base : Nat
  rest : Bytes
  deriving DecidableEq, Repr

/- RFC 9204 §5, verbatim:

   QPACK defines two settings for the HTTP/3 SETTINGS frame:

   SETTINGS_QPACK_MAX_TABLE_CAPACITY (0x01):  The default value is zero.
      See Section 3.2 for usage.  This is the equivalent of the
      SETTINGS_HEADER_TABLE_SIZE from HTTP/2.

   SETTINGS_QPACK_BLOCKED_STREAMS (0x07):  The default value is zero.
      See Section 2.1.2.
-/

/- RFC 9204 §2.1.4, verbatim:

   The Known Received Count is the total number of dynamic table
   insertions and duplications acknowledged by the decoder.  The encoder
   tracks the Known Received Count in order to identify which dynamic
   table entries can be referenced without potentially blocking a
   stream.  The decoder tracks the Known Received Count in order to be
   able to send Insert Count Increment instructions.

   A Section Acknowledgment instruction (Section 4.4.1) implies that the
   decoder has received all dynamic table state necessary to decode the
   field section.  If the Required Insert Count of the acknowledged
   field section is greater than the current Known Received Count, the
   Known Received Count is updated to that Required Insert Count value.

   An Insert Count Increment instruction (Section 4.4.3) increases the
   Known Received Count by its Increment parameter.  See Section 2.2.2.3
   for guidance.
-/

/- RFC 9204 §2.2.1, verbatim:

   Upon receipt of an encoded field section, the decoder examines the
   Required Insert Count.  When the Required Insert Count is less than
   or equal to the decoder's Insert Count, the field section can be
   processed immediately.  Otherwise, the stream on which the field
   section was received becomes blocked.

   While blocked, encoded field section data SHOULD remain in the
   blocked stream's flow-control window.  This data is unusable until
   the stream becomes unblocked, and releasing the flow control
   prematurely makes the decoder vulnerable to memory exhaustion
   attacks.  A stream becomes unblocked when the Insert Count becomes
   greater than or equal to the Required Insert Count for all encoded
   field sections the decoder has started reading from the stream.

   When processing encoded field sections, the decoder expects the
   Required Insert Count to equal the lowest possible value for the
   Insert Count with which the field section can be decoded, as
   prescribed in Section 2.1.2.  If it encounters a Required Insert
   Count smaller than expected, it MUST treat this as a connection error
   of type QPACK_DECOMPRESSION_FAILED; see Section 2.2.3.  If it
   encounters a Required Insert Count larger than expected, it MAY treat
   this as a connection error of type QPACK_DECOMPRESSION_FAILED.
-/

/- RFC 9204 §2.2.2.1, verbatim:

   After the decoder finishes decoding a field section encoded using
   representations containing dynamic table references, it MUST emit a
   Section Acknowledgment instruction (Section 4.4.1).  A stream may
   carry multiple field sections in the case of intermediate responses,
   trailers, and pushed requests.  The encoder interprets each
   Section Acknowledgment instruction as acknowledging the earliest
   unacknowledged field section containing dynamic table references sent
   on the given stream.
-/

/- RFC 9204 §2.2.2.2, verbatim:

   When an endpoint receives a stream reset before the end of a stream
   or before all encoded field sections are processed on that stream, or
   when it abandons reading of a stream, it generates a Stream
   Cancellation instruction; see Section 4.4.2.  This signals to the
   encoder that all references to the dynamic table on that stream are
   no longer outstanding.  A decoder with a maximum dynamic table
   capacity (Section 3.2.3) equal to zero MAY omit sending Stream
   Cancellations, because the encoder cannot have any dynamic table
   references.  An encoder cannot infer from this instruction that any
   updates to the dynamic table have been received.

   The Section Acknowledgment and Stream Cancellation instructions
   permit the encoder to remove references to entries in the dynamic
   table.  When an entry with an absolute index lower than the Known
   Received Count has zero references, then it is considered evictable;
   see Section 2.1.1.
-/

/- RFC 9204 §4.4.2, verbatim:

   When a stream is reset or reading is abandoned, the decoder emits a
   Stream Cancellation instruction.  The instruction starts with the
   '01' 2-bit pattern, followed by the stream ID of the affected stream
   encoded as a 6-bit prefix integer.

   This instruction is used as described in Section 2.2.2.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 0 | 1 |     Stream ID (6+)    |
   +---+---+-----------------------+

                       Figure 10: Stream Cancellation
-/

/-- The decoder's side of one connection.
* `maxTableCapacity`, `blockedStreams`: the SETTINGS_QPACK_MAX_TABLE_CAPACITY
  and SETTINGS_QPACK_BLOCKED_STREAMS this decoder sent (Section 5).
* `table`: its dynamic table.
* `knownReceived`: the Known Received Count it has told the encoder so far
  through its instructions (Section 2.1.4).
* `blocked`: every field section the decoder has started reading on a blocked
  stream and not yet decoded, in arrival order (Section 2.2.1).
* `toAck`: (stream ID, Required Insert Count) of each decoded field section
  with a non-zero declared Required Insert Count not yet acknowledged,
  oldest first (Section 2.2.2.1).
* `abandoned`: streams that were reset before their end or before all their
  encoded field sections were processed, or whose reading the decoder
  abandoned, and for which it has not yet sent a Stream Cancellation
  (Sections 2.2.2.2, 4.4.2). -/
structure DecoderState where
  maxTableCapacity : Nat
  blockedStreams : Nat
  table : DynTable := {}
  knownReceived : Nat := 0
  blocked : List BlockedSection := []
  toAck : List (Nat × Nat) := []
  abandoned : List Nat := []
  deriving DecidableEq, Repr

inductive SectionOutcome where
  /-- Section 2.2.1: the stream is blocked, either because this section's
  Required Insert Count is above the decoder's insert count or because an
  earlier section on the same stream is still blocked. The section is
  decoded later, once the stream becomes unblocked. -/
  | blocked (s : BlockedSection)
  /-- The field lines, in the order of their representations (Section 2.2),
  and the declared Required Insert Count. -/
  | decoded (requiredInsertCount : Nat) (lines : List FieldLine)
  | error (e : QpackError)
  deriving DecidableEq, Repr

/-- QPACK_DECOMPRESSION_FAILED, as a connection error. -/
def dfConnection : QpackError := ⟨.decompressionFailed, .connection⟩
/-- QPACK_DECOMPRESSION_FAILED, scope not stated by the RFC. -/
def dfEither : QpackError := ⟨.decompressionFailed, .either⟩

/- RFC 9204 §7.4, verbatim:

   If an implementation encounters a value larger than it is able to
   decode, this MUST be treated as a stream error of type
   QPACK_DECOMPRESSION_FAILED if on a request stream or a connection
   error of the appropriate type if on the encoder or decoder stream.
-/

/-- How a reading failure in a field section is reported. Section 7.4: a value
past the limits on a request stream is a stream error of type
QPACK_DECOMPRESSION_FAILED; that sentence does not prescribe the scope on a
push stream. Truncation and bad Huffman data are failures to
interpret the section (Section 6); the RFC gives no scope. -/
def sectionFail (failure : Fail) (requestStream : Bool := true) : QpackError :=
  match failure with
  | .overLimit => ⟨.decompressionFailed, if requestStream then .stream else .either⟩
  | .truncated => dfEither
  | .badHuffman => dfEither

/- RFC 9204 §2.2.1, verbatim:

   When processing encoded field sections, the decoder expects the
   Required Insert Count to equal the lowest possible value for the
   Insert Count with which the field section can be decoded, as
   prescribed in Section 2.1.2.  If it encounters a Required Insert
   Count smaller than expected, it MUST treat this as a connection error
   of type QPACK_DECOMPRESSION_FAILED; see Section 2.2.3.  If it
   encounters a Required Insert Count larger than expected, it MAY treat
   this as a connection error of type QPACK_DECOMPRESSION_FAILED.
-/

/- RFC 9204 §2.2.3, verbatim:

   If the decoder encounters a reference in a field line representation
   to a dynamic table entry that has already been evicted or that has an
   absolute index greater than or equal to the declared Required Insert
   Count (Section 4.5.1), it MUST treat this as a connection error of
   type QPACK_DECOMPRESSION_FAILED.
-/

/- RFC 9204 §3.1, verbatim:

   When the decoder encounters an invalid static table index in a field
   line representation, it MUST treat this as a connection error of type
   QPACK_DECOMPRESSION_FAILED.  If this index is received on the encoder
   stream, this MUST be treated as a connection error of type
   QPACK_ENCODER_STREAM_ERROR.
-/

/-- Resolving a reference in a field section with Required Insert Count `ric`
and Base `base`. Returns the entry and, for a dynamic reference, its
absolute index.
* Static: an invalid index is a connection error (Section 3.1).
* Relative: absolute index Base - 1 - index (Section 3.2.5). An index at or
  past Base names no entry (it would be negative); the RFC gives no scope.
* Post-Base: absolute index Base + index (Section 3.2.6).
* Dynamic, both kinds: an absolute index ≥ RIC, or an entry already evicted,
  is a connection error (Section 2.2.3). -/
def resolveFieldRef (t : DynTable) (ric base : Nat) : FieldRef → Except QpackError (Entry × Option Nat)
  | .static i =>
    match staticEntry i with
    | some e => .ok (e, none)
    | none => .error dfConnection
  | .relative i =>
    if i < base then resolveAbs (base - 1 - i) else .error dfEither
  | .postBase i => resolveAbs (base + i)
where
  resolveAbs (a : Nat) : Except QpackError (Entry × Option Nat) :=
    if a ≥ ric then .error dfConnection
    else
      match t.getAbs a with
      | some e => .ok (e, some a)
      | none => .error dfConnection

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

/-- The field line a representation stands for (Sections 4.5.2 to 4.5.6), and
the absolute index it references, if dynamic. An indexed line takes name and
value from the entry; a literal with name reference takes only the name; the
N bit is carried in `neverIndex`. -/
def resolveRep (t : DynTable) (ric base : Nat) : Rep → Except QpackError (FieldLine × Option Nat)
  | .indexed r =>
    match resolveFieldRef t ric base r with
    | .error e => .error e
    | .ok (e, a) => .ok (⟨e.name, e.value, false⟩, a)
  | .literalRef n r v =>
    match resolveFieldRef t ric base r with
    | .error e => .error e
    | .ok (e, a) => .ok (⟨e.name, v, n⟩, a)
  | .literal n name v => .ok (⟨name, v, n⟩, none)

/- RFC 9204 §2.2, verbatim:

   The decoder MUST emit field lines in the order their representations
   appear in the encoded field section.
-/

/-- Decodes the representations after the prefix, in order, until the
section's octets are used up. Also returns one more than the largest dynamic
absolute index referenced (0 if none): the lowest Required Insert Count that
could decode the section (Section 2.1.2). -/
def decodeLines (lim : Limits) (t : DynTable) (ric base : Nat) (bytes : Bytes)
    (requestStream : Bool := true) :
    Except QpackError (List FieldLine × Nat) :=
  go (bytes.length + 1) [] 0 bytes
where
  go : Nat → List FieldLine → Nat → Bytes → Except QpackError (List FieldLine × Nat)
    | 0, acc, need, _ => .ok (acc.reverse, need)
    | f + 1, acc, need, rest =>
      if rest.isEmpty then .ok (acc.reverse, need) else
      match parseRep lim rest with
      | .error e => .error (sectionFail e requestStream)
      | .ok (rep, rest') =>
        match resolveRep t ric base rep with
        | .error e => .error e
        | .ok (line, a) =>
          let need := match a with
            | some a => max need (a + 1)
            | none => need
          go f (line :: acc) need rest'

/-- The distinct stream IDs of the held sections. -/
def streamIds (l : List BlockedSection) : List Nat := (l.map (·.streamId)).eraseDups

/- RFC 9204 §2.2.1, verbatim:

   Upon receipt of an encoded field section, the decoder examines the
   Required Insert Count.  When the Required Insert Count is less than
   or equal to the decoder's Insert Count, the field section can be
   processed immediately.  Otherwise, the stream on which the field
   section was received becomes blocked.

   While blocked, encoded field section data SHOULD remain in the
   blocked stream's flow-control window.  This data is unusable until
   the stream becomes unblocked, and releasing the flow control
   prematurely makes the decoder vulnerable to memory exhaustion
   attacks.  A stream becomes unblocked when the Insert Count becomes
   greater than or equal to the Required Insert Count for all encoded
   field sections the decoder has started reading from the stream.

   When processing encoded field sections, the decoder expects the
   Required Insert Count to equal the lowest possible value for the
   Insert Count with which the field section can be decoded, as
   prescribed in Section 2.1.2.  If it encounters a Required Insert
   Count smaller than expected, it MUST treat this as a connection error
   of type QPACK_DECOMPRESSION_FAILED; see Section 2.2.3.  If it
   encounters a Required Insert Count larger than expected, it MAY treat
   this as a connection error of type QPACK_DECOMPRESSION_FAILED.
-/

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

/-- Section 2.2.1: the streams that are blocked at insert count `ic`. A stream
is blocked while some section the decoder has started reading on it has a
Required Insert Count above the insert count; a stream whose held sections
are all covered is unblocked, even before they are resumed, and does not
count toward SETTINGS_QPACK_BLOCKED_STREAMS (Section 2.1.2). -/
def blockedStreamIds (l : List BlockedSection) (ic : Nat) : List Nat :=
  streamIds (l.filter fun b => decide (b.ric > ic))

/- RFC 9204 §2.2.1, verbatim:

   When processing encoded field sections, the decoder expects the
   Required Insert Count to equal the lowest possible value for the
   Insert Count with which the field section can be decoded, as
   prescribed in Section 2.1.2.  If it encounters a Required Insert
   Count smaller than expected, it MUST treat this as a connection error
   of type QPACK_DECOMPRESSION_FAILED; see Section 2.2.3.  If it
   encounters a Required Insert Count larger than expected, it MAY treat
   this as a connection error of type QPACK_DECOMPRESSION_FAILED.
-/

/-- Decoding the representations of a section whose stream is not blocked,
with Required Insert Count `ric` and Base `base`. Every representation is
decoded against the table. A RIC smaller than needed cannot pass (Section
2.2.3 rejects each reference at or past RIC). A RIC larger than needed is a
connection error if the policy says so (Section 2.2.1, MAY). -/
def decodeBody (lim : Limits) (pol : DecoderPolicy) (t : DynTable) (ric base : Nat)
    (bytes : Bytes) (requestStream : Bool := true) : SectionOutcome :=
  match decodeLines lim t ric base bytes requestStream with
  | .error e => .error e
  | .ok (lines, need) =>
    if ric > need ∧ pol.rejectExcessRequiredInsertCount then .error dfConnection
    else .decoded ric lines

/- RFC 9114 §6.1, verbatim:

   All client-initiated bidirectional streams are used for HTTP requests
   and responses.  A bidirectional stream ensures that the response can
   be readily correlated with the request.  These streams are referred
   to as request streams.

   This means that the client's first request occurs on QUIC stream 0,
   with subsequent requests on streams 4, 8, and so on.  In order to
   permit these streams to open, an HTTP/3 server SHOULD configure non-
   zero minimum values for the number of permitted streams and the
   initial stream flow-control window.  So as to not unnecessarily limit
   parallelism, at least 100 request streams SHOULD be permitted at a
   time.

   HTTP/3 does not use server-initiated bidirectional streams, though an
   extension could define a use for these streams.  Clients MUST treat
   receipt of a server-initiated bidirectional stream as a connection
   error of type H3_STREAM_CREATION_ERROR unless such an extension has
   been negotiated.
-/

/- RFC 9114 §6.2, verbatim:

   Each endpoint needs to create at least one unidirectional stream for
   the HTTP control stream.  QPACK requires two additional
   unidirectional streams, and other extensions might require further
   streams.  Therefore, the transport parameters sent by both clients
   and servers MUST allow the peer to create at least three
   unidirectional streams.  These transport parameters SHOULD also
   provide at least 1,024 bytes of flow-control credit to each
   unidirectional stream.

   Note that an endpoint is not required to grant additional credits to
   create more unidirectional streams if its peer consumes all the
   initial credits before creating the critical unidirectional streams.
   Endpoints SHOULD create the HTTP control stream as well as the
   unidirectional streams required by mandatory extensions (such as the
   QPACK encoder and decoder streams) first, and then create additional
   streams as allowed by their peer.

   If the stream header indicates a stream type that is not supported by
   the recipient, the remainder of the stream cannot be consumed as the
   semantics are unknown.  Recipients of unknown stream types MUST
   either abort reading of the stream or discard incoming data without
   further processing.  If reading is aborted, the recipient SHOULD use
   the H3_STREAM_CREATION_ERROR error code or a reserved error code
   (Section 8.1).  The recipient MUST NOT consider unknown stream types
   to be a connection error of any kind.

   As certain stream types can affect connection state, a recipient
   SHOULD NOT discard data from incoming unidirectional streams prior to
   reading the stream type.

   Implementations MAY send stream types before knowing whether the peer
   supports them.  However, stream types that could modify the state or
   semantics of existing protocol components, including QPACK or other
   extensions, MUST NOT be sent until the peer is known to support them.

   A sender can close or reset a unidirectional stream unless otherwise
   specified.  A receiver MUST tolerate unidirectional streams being
   closed or reset prior to the reception of the unidirectional stream
   header.
-/

/-- RFC 9114 Sections 6.1 and 6.2: request streams are client-initiated
bidirectional streams, whose QUIC stream IDs are multiples of four. Push
streams are server-initiated unidirectional streams. The enclosing HTTP/3
layer checks that the stream can carry field sections. -/
def isRequestStream (sid : Nat) : Bool := sid % 4 == 0

/- RFC 9204 §2.1.2, verbatim:

   The decoder specifies an upper bound on the number of streams that
   can be blocked using the SETTINGS_QPACK_BLOCKED_STREAMS setting; see
   Section 5.  An encoder MUST limit the number of streams that could
   become blocked to the value of SETTINGS_QPACK_BLOCKED_STREAMS at all
   times.  If a decoder encounters more blocked streams than it promised
   to support, it MUST treat this as a connection error of type
   QPACK_DECOMPRESSION_FAILED.
-/

/- RFC 9204 §2.2.1, verbatim:

   While blocked, encoded field section data SHOULD remain in the
   blocked stream's flow-control window.  This data is unusable until
   the stream becomes unblocked, and releasing the flow control
   prematurely makes the decoder vulnerable to memory exhaustion
   attacks.  A stream becomes unblocked when the Insert Count becomes
   greater than or equal to the Required Insert Count for all encoded
   field sections the decoder has started reading from the stream.
-/

/-- Decoding one extracted encoded field section that arrived on stream
`sid` (excluding the Push ID in a PUSH_PROMISE frame, RFC 9114 Section 7.2.5).
1. Required Insert Count (8+), reconstructed by Section 4.5.1.1.
2. Sign and Delta Base (7+), giving Base by Section 4.5.1.2.
3. The stream is blocked if the RIC is above the decoder's insert count, or if
   the decoder still holds an earlier blocked section on the same stream: a
   stream becomes unblocked only when the insert count reaches the RIC of
   "all encoded field sections the decoder has started reading from the
   stream" (Section 2.2.1), so a later section never overtakes an earlier
   one. The section is then held. Only streams with a held section whose
   RIC is above the insert count are blocked (`blockedStreamIds`); a held
   stream already unblocked by the insert count is not. If this section's
   RIC is above the insert count and that makes more blocked streams than the
   decoder's SETTINGS_QPACK_BLOCKED_STREAMS, it is a connection error of type
   QPACK_DECOMPRESSION_FAILED (Section 2.1.2).
4. Otherwise the representations are decoded by `decodeBody`. -/
def decodeSection (lim : Limits) (pol : DecoderPolicy) (st : DecoderState) (sid : Nat)
    (bytes : Bytes) : SectionOutcome :=
  match bytes with
  | [] => .error dfEither
  | b0 :: r0 =>
    match readInt lim .requiredInsertCount 8 b0 r0 with
    | .error e => .error (sectionFail e (isRequestStream sid))
    | .ok (enc, r1) =>
      match decodeRequiredInsertCount st.maxTableCapacity st.table.insertCount enc with
      | none => .error dfConnection
      | some ric =>
        match r1 with
        | [] => .error dfEither
        | b1 :: r2 =>
          match readInt lim .deltaBase 7 b1 r2 with
          | .error e => .error (sectionFail e (isRequestStream sid))
          | .ok (delta, r3) =>
            match decodeBase ric (b1.toNat ≥ 0x80) delta with
            | none => .error dfEither
            | some base =>
              let ic := st.table.insertCount
              if ric > ic ∨ sid ∈ streamIds st.blocked then
                let ids := blockedStreamIds st.blocked ic
                let ids := if ric > ic ∧ sid ∉ ids then sid :: ids else ids
                if ids.length > st.blockedStreams then .error dfConnection
                else .blocked ⟨sid, ric, base, r3⟩
              else decodeBody lim pol st.table ric base r3 (isRequestStream sid)

/- RFC 9204 §2.2.1, verbatim:

   Upon receipt of an encoded field section, the decoder examines the
   Required Insert Count.  When the Required Insert Count is less than
   or equal to the decoder's Insert Count, the field section can be
   processed immediately.  Otherwise, the stream on which the field
   section was received becomes blocked.

   While blocked, encoded field section data SHOULD remain in the
   blocked stream's flow-control window.  This data is unusable until
   the stream becomes unblocked, and releasing the flow control
   prematurely makes the decoder vulnerable to memory exhaustion
   attacks.  A stream becomes unblocked when the Insert Count becomes
   greater than or equal to the Required Insert Count for all encoded
   field sections the decoder has started reading from the stream.

   When processing encoded field sections, the decoder expects the
   Required Insert Count to equal the lowest possible value for the
   Insert Count with which the field section can be decoded, as
   prescribed in Section 2.1.2.  If it encounters a Required Insert
   Count smaller than expected, it MUST treat this as a connection error
   of type QPACK_DECOMPRESSION_FAILED; see Section 2.2.3.  If it
   encounters a Required Insert Count larger than expected, it MAY treat
   this as a connection error of type QPACK_DECOMPRESSION_FAILED.
-/


/- RFC 9204 §2.2.2.1, verbatim:

   After the decoder finishes decoding a field section encoded using
   representations containing dynamic table references, it MUST emit a
   Section Acknowledgment instruction (Section 4.4.1).  A stream may
   carry multiple field sections in the case of intermediate responses,
   trailers, and pushed requests.  The encoder interprets each
   Section Acknowledgment instruction as acknowledging the earliest
   unacknowledged field section containing dynamic table references sent
   on the given stream.
-/

/-- The decoder's state after a section outcome on stream `sid`. A blocked
section is held. A decoded section (fresh, or the earliest held section of
`sid` when resumed) is no longer held, and with a non-zero declared Required
Insert Count it is owed a Section Acknowledgment (Sections 2.2.2.1, 4.4.1). -/
def DecoderState.afterSection (st : DecoderState) (sid : Nat) : SectionOutcome → DecoderState
  | .blocked b => { st with blocked := st.blocked ++ [b] }
  | .decoded ric _ =>
    let st := { st with blocked := st.blocked.eraseP (·.streamId == sid) }
    if ric = 0 then st else { st with toAck := st.toAck ++ [(sid, ric)] }
  | .error _ => st

/- RFC 9204 §2.2.2.2, verbatim:

   When an endpoint receives a stream reset before the end of a stream
   or before all encoded field sections are processed on that stream, or
   when it abandons reading of a stream, it generates a Stream
   Cancellation instruction; see Section 4.4.2.  This signals to the
   encoder that all references to the dynamic table on that stream are
   no longer outstanding.  A decoder with a maximum dynamic table
   capacity (Section 3.2.3) equal to zero MAY omit sending Stream
   Cancellations, because the encoder cannot have any dynamic table
   references.  An encoder cannot infer from this instruction that any
   updates to the dynamic table have been received.

   The Section Acknowledgment and Stream Cancellation instructions
   permit the encoder to remove references to entries in the dynamic
   table.  When an entry with an absolute index lower than the Known
   Received Count has zero references, then it is considered evictable;
   see Section 2.1.1.
-/

/- RFC 9204 §4.4.2, verbatim:

   When a stream is reset or reading is abandoned, the decoder emits a
   Stream Cancellation instruction.  The instruction starts with the
   '01' 2-bit pattern, followed by the stream ID of the affected stream
   encoded as a 6-bit prefix integer.

   This instruction is used as described in Section 2.2.2.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 0 | 1 |     Stream ID (6+)    |
   +---+---+-----------------------+

                       Figure 10: Stream Cancellation
-/

/- RFC 9204 §2.2.2.1, verbatim:

   After the decoder finishes decoding a field section encoded using
   representations containing dynamic table references, it MUST emit a
   Section Acknowledgment instruction (Section 4.4.1).  A stream may
   carry multiple field sections in the case of intermediate responses,
   trailers, and pushed requests.  The encoder interprets each
   Section Acknowledgment instruction as acknowledging the earliest
   unacknowledged field section containing dynamic table references sent
   on the given stream.
-/

/-- Sections 2.2.2.2, 4.4.2: stream `sid` was reset before its end or before
all its encoded field sections were processed, or the decoder abandoned
reading it. Its held sections will never be decoded; a Stream Cancellation
for it becomes due. Sections already decoded stay owed their
acknowledgments (Section 2.2.2.1 has no exception). -/
def DecoderState.onAbandon (st : DecoderState) (sid : Nat) : DecoderState :=
  { st with
    blocked := st.blocked.filter (·.streamId != sid)
    abandoned := if sid ∈ st.abandoned then st.abandoned else st.abandoned ++ [sid] }

/- RFC 9204 §2.2.2.1, verbatim:

   After the decoder finishes decoding a field section encoded using
   representations containing dynamic table references, it MUST emit a
   Section Acknowledgment instruction (Section 4.4.1).  A stream may
   carry multiple field sections in the case of intermediate responses,
   trailers, and pushed requests.  The encoder interprets each
   Section Acknowledgment instruction as acknowledging the earliest
   unacknowledged field section containing dynamic table references sent
   on the given stream.
-/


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

/-- Sections 2.2 and 3.2: the initial decoder has an empty table and no
pending sections or feedback. The settings are the values it advertises. -/
def DecoderState.initial (maxTableCapacity blockedStreams : Nat) : DecoderState :=
  { maxTableCapacity, blockedStreams }

end Qpack

end
