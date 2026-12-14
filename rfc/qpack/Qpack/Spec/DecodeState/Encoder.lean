module

public import Qpack.Spec.DecodeState
public import Qpack.Spec.DecodeState.DecoderRules

section

@[expose] public section

namespace Qpack

/-! ## Encoder state and what an encoder may send (Sections 2.1, 3.2, 4.3, 4.5) -/

/- RFC 9204 §2.1, verbatim:

   An encoder converts a header or trailer section into a series of
   representations by emitting either an indexed or a literal
   representation for each field line in the list; see Section 4.5.
   Indexed representations achieve high compression by replacing the
   literal name and possibly the value with an index to either the
   static or dynamic table.  References to the static table and literal
   representations do not require any dynamic state and never risk head-
   of-line blocking.  References to the dynamic table risk head-of-line
   blocking if the encoder has not received an acknowledgment indicating
   the entry is available at the decoder.

   An encoder MAY insert any entry in the dynamic table it chooses; it
   is not limited to field lines it is compressing.

   QPACK preserves the ordering of field lines within each field
   section.  An encoder MUST emit field representations in the order
   they appear in the input field section.

   QPACK is designed to place the burden of optional state tracking on
   the encoder, resulting in relatively simple decoders.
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

/- RFC 9204 §4.5, verbatim:

   An encoded field section consists of a prefix and a possibly empty
   sequence of representations defined in this section.  Each
   representation corresponds to a single field line.  These
   representations reference the static table or the dynamic table in a
   particular state, but they do not modify that state.

   Encoded field sections are carried in frames on streams defined by
   the enclosing protocol.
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

/- RFC 9204 §4.4.1, verbatim:

   After processing an encoded field section whose declared Required
   Insert Count is not zero, the decoder emits a Section Acknowledgment
   instruction.  The instruction starts with the '1' 1-bit pattern,
   followed by the field section's associated stream ID encoded as a
   7-bit prefix integer; see Section 4.1.1.

   This instruction is used as described in Sections 2.1.4 and 2.2.2.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 1 |      Stream ID (7+)       |
   +---+---------------------------+

                      Figure 9: Section Acknowledgment

   If an encoder receives a Section Acknowledgment instruction referring
   to a stream on which every encoded field section with a non-zero
   Required Insert Count has already been acknowledged, this MUST be
   treated as a connection error of type QPACK_DECODER_STREAM_ERROR.

   The Section Acknowledgment instruction might increase the Known
   Received Count; see Section 2.1.4.
-/

/-- A sent field section with a non-zero Required Insert Count that is not yet
acknowledged: its stream, Required Insert Count, the absolute indices it
references, and whether its stream was cancelled. A cancelled section's
references are no longer outstanding (Section 2.2.2.2), but the section was
not acknowledged, so a later Section Acknowledgment can still name it
(Sections 2.2.2.1, 4.4.1). Section 2.1.1: "an encoder that uses the dynamic
table has to keep track of each dynamic table entry referenced by each field
section until those representations are acknowledged by the decoder". -/
structure Outstanding where
  stream : Nat
  required : Nat
  references : List Nat
  cancelled : Bool := false
  deriving DecidableEq, Repr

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

/- RFC 9204 §4.4.1, verbatim:

   After processing an encoded field section whose declared Required
   Insert Count is not zero, the decoder emits a Section Acknowledgment
   instruction.  The instruction starts with the '1' 1-bit pattern,
   followed by the field section's associated stream ID encoded as a
   7-bit prefix integer; see Section 4.1.1.

   This instruction is used as described in Sections 2.1.4 and 2.2.2.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 1 |      Stream ID (7+)       |
   +---+---------------------------+

                      Figure 9: Section Acknowledgment

   If an encoder receives a Section Acknowledgment instruction referring
   to a stream on which every encoded field section with a non-zero
   Required Insert Count has already been acknowledged, this MUST be
   treated as a connection error of type QPACK_DECODER_STREAM_ERROR.

   The Section Acknowledgment instruction might increase the Known
   Received Count; see Section 2.1.4.
-/

/-- Section 2.2.2.2: after a Stream Cancellation, "all references to the
dynamic table on that stream are no longer outstanding". The section is not
acknowledged, so its stream and Required Insert Count stay for a later
Section Acknowledgment (Sections 2.1.4 and 4.4.1). -/
def Outstanding.cancel (entry : Outstanding) : Outstanding :=
  { entry with references := [], cancelled := true }


/- RFC 9204 §5, verbatim:

   QPACK defines two settings for the HTTP/3 SETTINGS frame:

   SETTINGS_QPACK_MAX_TABLE_CAPACITY (0x01):  The default value is zero.
      See Section 3.2 for usage.  This is the equivalent of the
      SETTINGS_HEADER_TABLE_SIZE from HTTP/2.

   SETTINGS_QPACK_BLOCKED_STREAMS (0x07):  The default value is zero.
      See Section 2.1.2.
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

/-- The encoder's side of one connection.
* `maxTableCapacity`, `blockedStreams`: the peer decoder's settings (Section 5,
  and Section 3.2.3 for the value in force before SETTINGS arrive).
* `table`: the encoder's dynamic table.
* `knownReceived`: Known Received Count (Section 2.1.4).
* `outstanding`: unacknowledged field sections with a non-zero Required
  Insert Count, oldest first.
The N bit belongs to a field occurrence, not to all equal table entries.
`EncoderMayInsertField` checks that occurrence at insertion time
(Sections 4.5.4 and 7.1.3). -/
structure EncoderState where
  maxTableCapacity : Nat
  blockedStreams : Nat
  table : DynTable := {}
  knownReceived : Nat := 0
  outstanding : List Outstanding := []
  deriving DecidableEq, Repr

/- RFC 9204 §2.1.1, verbatim:

   Inserting entries into the dynamic table might not be possible if the
   table contains entries that cannot be evicted.

   A dynamic table entry cannot be evicted immediately after insertion,
   even if it has never been referenced.  Once the insertion of a
   dynamic table entry has been acknowledged and there are no
   outstanding references to the entry in unacknowledged
   representations, the entry becomes evictable.  Note that references
   on the encoder stream never preclude the eviction of an entry,
   because those references are guaranteed to be processed before the
   instruction evicting the entry.

   If the dynamic table does not contain enough room for a new entry
   without evicting other entries, and the entries that would be evicted
   are not evictable, the encoder MUST NOT insert that entry into the
   dynamic table (including duplicates of existing entries).  In order
   to avoid this, an encoder that uses the dynamic table has to keep
   track of each dynamic table entry referenced by each field section
   until those representations are acknowledged by the decoder; see
   Section 4.4.1.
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

/-- Sections 2.1.1, 2.2.2.2: an entry is evictable once its insertion is
acknowledged (absolute index below the Known Received Count) and no
unacknowledged, uncancelled field section references it. References on the
encoder stream never count. -/
def EncoderState.evictable (st : EncoderState) (a : Nat) : Prop :=
  a < st.knownReceived ∧ ∀ o ∈ st.outstanding, o.cancelled = false → a ∉ o.references

/- RFC 9114 §7.2.4.2, verbatim:

   An HTTP implementation MUST NOT send frames or requests that would be
   invalid based on its current understanding of the peer's settings.
-/

/- RFC 9204 §2.1.1, verbatim:

   If the dynamic table does not contain enough room for a new entry
   without evicting other entries, and the entries that would be evicted
   are not evictable, the encoder MUST NOT insert that entry into the
   dynamic table (including duplicates of existing entries).  In order
   to avoid this, an encoder that uses the dynamic table has to keep
   track of each dynamic table entry referenced by each field section
   until those representations are acknowledged by the decoder; see
   Section 4.4.1.
-/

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

   To bound the memory requirements of the decoder, the decoder limits
   the maximum value the encoder is permitted to set for the dynamic
   table capacity.  In HTTP/3, this limit is determined by the value of
   SETTINGS_QPACK_MAX_TABLE_CAPACITY sent by the decoder; see Section 5.
   The encoder MUST NOT set a dynamic table capacity that exceeds this
   maximum, but it can choose to use a lower dynamic table capacity; see
   Section 4.3.1.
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

/-- What an encoder may send on its encoder stream.
* Nothing at all while the decoder's maximum table capacity is zero
  (Section 3.2.3).
* Set Dynamic Table Capacity: at most the decoder's maximum (Sections 3.2.3,
  4.3.1), and evicting only evictable entries (Section 4.3.1).
* An insert or duplicate: its name or entry reference resolves (Sections 3.1,
  2.2.3), the new entry fits the capacity (Section 3.2.2), and every entry it
  evicts is evictable (Sections 2.1.1, 3.2.2: "the encoder MUST NOT insert
  that entry ... (including duplicates of existing entries)"). This is the
  table rule; inserting an application field additionally requires
  `EncoderMayInsertField`. Independent speculative insertions are permitted
  by Section 2.1. -/
def EncoderMaySend (st : EncoderState) (i : EncoderInstr) : Prop :=
  st.maxTableCapacity ≠ 0 ∧
  match i with
  | .setCapacity c =>
    c ≤ st.maxTableCapacity ∧ ∀ a ∈ st.table.evictedFor c, st.evictable a
  | _ =>
    ∃ e, insertedEntry st.table i = some e ∧ e.size ≤ st.table.capacity ∧
      ∀ a ∈ st.table.evictedFor (st.table.capacity - e.size), st.evictable a

/- RFC 9204 §7.1.3, verbatim:

   An intermediary MUST NOT re-encode a value that uses a literal
   representation with the 'N' bit set with another representation that
   would index it.  If QPACK is used for re-encoding, a literal
   representation with the 'N' bit set MUST be used.  If HPACK is used
   for re-encoding, the never-indexed literal representation (see
   Section 6.2.3 of [RFC7541]) MUST be used.
-/

/-- Sections 2.1, 4.5.4 and 7.1.3: inserting this particular input field
requires its permission to index and must insert exactly its name and value.
An equal, unprotected occurrence does not change this occurrence's N bit. -/
def EncoderMayInsertField (st : EncoderState) (line : FieldLine) (i : EncoderInstr) : Prop :=
  line.neverIndex = false ∧
  insertedEntry st.table i = some ⟨line.name, line.value⟩ ∧ EncoderMaySend st i

/-- The encoder's table after sending an allowed instruction: the same update
the decoder makes. -/
def EncoderState.afterSend (st : EncoderState) (i : EncoderInstr) : EncoderState :=
  match applyEncoderInstr st.maxTableCapacity st.table i with
  | some t => { st with table := t }
  | none => st


/- RFC 9204 §4.4.1, verbatim:

   If an encoder receives a Section Acknowledgment instruction referring
   to a stream on which every encoded field section with a non-zero
   Required Insert Count has already been acknowledged, this MUST be
   treated as a connection error of type QPACK_DECODER_STREAM_ERROR.
-/

/- RFC 9204 §4.4.3, verbatim:

   An encoder that receives an Increment field equal to zero, or one
   that increases the Known Received Count beyond what the encoder has
   sent, MUST treat this as a connection error of type
   QPACK_DECODER_STREAM_ERROR.
-/

/-- Encoder side, Section 4.4: the effect of one decoder instruction. `none`
is a connection error of type QPACK_DECODER_STREAM_ERROR, raised for: a
Section Acknowledgment on a stream on which every section with a non-zero RIC
has already been acknowledged (4.4.1; a cancelled section was not
acknowledged, so it does not count as acknowledged here); an Increment of
zero, or one that takes the Known Received Count past the number of
insertions the encoder has sent (4.4.3).
* Section Acknowledgment: acknowledges the earliest unacknowledged section
  with dynamic references on that stream, cancelled or not (2.2.2.1), and
  raises the Known Received Count to its RIC if lower (2.1.4).
* Stream Cancellation: every reference on that stream is no longer
  outstanding (2.2.2.2). It says nothing about received inserts, and it
  acknowledges nothing.
* Insert Count Increment: adds to the Known Received Count (4.4.3). -/
def applyDecoderInstr (st : EncoderState) : DecoderInstr → Option EncoderState
  | .sectionAck sid =>
    match st.outstanding.find? (fun o => o.stream == sid) with
    | none => none
    | some o => some { st with
        outstanding := st.outstanding.erase o
        knownReceived := max st.knownReceived o.required }
  | .streamCancel sid => some { st with
      outstanding := st.outstanding.map fun o =>
        if o.stream == sid then o.cancel else o }
  | .insertCountIncrement k =>
    if k = 0 ∨ st.knownReceived + k > st.table.insertCount then none
    else some { st with knownReceived := st.knownReceived + k }

def decoderStreamError : QpackError := ⟨.decoderStreamError, .connection⟩

inductive DecoderStreamResult where
  | ok (st : EncoderState) (applied : List DecoderInstr) (pending : Bytes)
  | error (e : QpackError)
  deriving DecidableEq, Repr

/- RFC 9204 §4.4, verbatim:

   A decoder sends decoder instructions on the decoder stream to inform
   the encoder about the processing of field sections and table updates
   to ensure consistency of the dynamic table.
-/

/- RFC 9204 §7.4, verbatim:

   An implementation of QPACK needs to ensure that large values for
   integers, long encoding for integers, or long string literals do not
   create security weaknesses.

   An implementation has to set a limit for the values it accepts for
   integers, as well as for the encoded length; see Section 4.1.1.  In
   the same way, it has to set a limit to the length it accepts for
   string literals; see Section 4.1.2.  These limits SHOULD be large
   enough to process the largest individual field the HTTP
   implementation can be configured to accept.

   If an implementation encounters a value larger than it is able to
   decode, this MUST be treated as a stream error of type
   QPACK_DECOMPRESSION_FAILED if on a request stream or a connection
   error of the appropriate type if on the encoder or decoder stream.
-/

/-- The encoder reading its peer's decoder stream, in order. Input that ends
inside an instruction waits; an integer past the limits or a failed
`applyDecoderInstr` is a connection error of type QPACK_DECODER_STREAM_ERROR
(Sections 4.4, 7.4). -/
def processDecoderStream (lim : Limits) (st : EncoderState) (bytes : Bytes) : DecoderStreamResult :=
  go (bytes.length + 1) st [] bytes
where
  go : Nat → EncoderState → List DecoderInstr → Bytes → DecoderStreamResult
    | 0, st, done, rest => .ok st done.reverse rest
    | f + 1, st, done, rest =>
      if rest.isEmpty then .ok st done.reverse rest else
      match parseDecoderInstr lim rest with
      | .error .truncated => .ok st done.reverse rest
      | .error _ => .error decoderStreamError
      | .ok (i, rest') =>
        match applyDecoderInstr st i with
        | none => .error decoderStreamError
        | some st' => go f st' (i :: done) rest'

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

/-- Encoder side: the entry a reference in a field section names in the
encoder's table, with its absolute index if dynamic. Relative indices count
down from Base - 1 and must stay below Base; post-Base indices count up from
Base (Sections 3.2.5, 3.2.6). -/
def lookupFieldRef (t : DynTable) (base : Nat) : FieldRef → Option (Entry × Option Nat)
  | .static i => (staticEntry i).map fun e => (e, none)
  | .relative i =>
    if i < base then (t.getAbs (base - 1 - i)).map fun e => (e, some (base - 1 - i)) else none
  | .postBase i => (t.getAbs (base + i)).map fun e => (e, some (base + i))

/-- The dynamic absolute index a representation references, if any. -/
def repRef (t : DynTable) (base : Nat) : Rep → Option Nat
  | .indexed r => (lookupFieldRef t base r).bind Prod.snd
  | .literalRef _ r _ => (lookupFieldRef t base r).bind Prod.snd
  | .literal _ _ _ => none

/- RFC 9204 §4.5.4, verbatim:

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
-/

/- RFC 9204 §7.1.3, verbatim:

   An intermediary MUST NOT re-encode a value that uses a literal
   representation with the 'N' bit set with another representation that
   would index it.  If QPACK is used for re-encoding, a literal
   representation with the 'N' bit set MUST be used.  If HPACK is used
   for re-encoding, the never-indexed literal representation (see
   Section 6.2.3 of [RFC7541]) MUST be used.
-/

/-- Which representations may stand for field line `l` (Sections 4.5.2 to
4.5.6, 7.1.3), given the encoder's table and the Base.
* Indexed: the referenced entry has exactly the line's name and value.
* Literal with name reference: the entry's name is the line's name, the value
  is the line's value.
* Literal with literal name: name and value are the line's.
* A line with `neverIndex` (received with the N bit set, or one the encoder
  protects) MUST use a literal representation with the N bit set
  (Sections 4.5.4, 7.1.3). The N bit may be set on any literal. -/
def RepFor (t : DynTable) (base : Nat) (rep : Rep) (l : FieldLine) : Prop :=
  match rep with
  | .indexed r =>
    l.neverIndex = false ∧ ∃ e a, lookupFieldRef t base r = some (e, a) ∧ e.name = l.name ∧ e.value = l.value
  | .literalRef n r v =>
    (l.neverIndex → n = true) ∧ v = l.value ∧
      ∃ e a, lookupFieldRef t base r = some (e, a) ∧ e.name = l.name
  | .literal n name v => (l.neverIndex → n = true) ∧ name = l.name ∧ v = l.value


/- RFC 9204 §2.1.2, verbatim:

   The decoder specifies an upper bound on the number of streams that
   can be blocked using the SETTINGS_QPACK_BLOCKED_STREAMS setting; see
   Section 5.  An encoder MUST limit the number of streams that could
   become blocked to the value of SETTINGS_QPACK_BLOCKED_STREAMS at all
   times.  If a decoder encounters more blocked streams than it promised
   to support, it MUST treat this as a connection error of type
   QPACK_DECOMPRESSION_FAILED.
-/

/-- Section 2.1.2: the streams that could become blocked are those with an
unacknowledged section whose RIC is above the Known Received Count (a
cancelled stream is no longer read, so it cannot block). Sending
a section with Required Insert Count `ric` on stream `sid` must keep their
number within the decoder's SETTINGS_QPACK_BLOCKED_STREAMS ("at all
times"). -/
def EncoderState.blockingOk (st : EncoderState) (sid ric : Nat) : Prop :=
  let ids := (st.outstanding.filter (fun o => !o.cancelled && o.required > st.knownReceived)).map
    (·.stream) |>.eraseDups
  let ids := if ric > st.knownReceived ∧ sid ∉ ids then sid :: ids else ids
  ids.length ≤ st.blockedStreams


/- RFC 9204 §2.1, verbatim:

   QPACK preserves the ordering of field lines within each field
   section.  An encoder MUST emit field representations in the order
   they appear in the input field section.
-/

/-- What an encoder may send as the encoded field section for field lines
`lines` on stream `sid`: some Base, one representation per line in the same
order (Section 2.1: "MUST emit field representations in the order they
appear in the input field section"), each one allowed by `RepFor`, the
Required Insert Count exactly as Section 2.1.2 defines it (a decoder MUST
reject a smaller one and MAY reject a larger one, Section 2.2.1), the
blocked-stream limit kept, and every permitted wire encoding. The same
representation witnesses determine both the bytes and `refs`; these cannot
be chosen independently for reference tracking (Section 2.1.1). -/
def EncodedSection (st : EncoderState) (sid : Nat) (lines : List FieldLine)
    (bytes : Bytes) (refs : List Nat) : Prop :=
  ∃ (base : Nat) (reps : List Rep) (chunks : List Bytes) (prefixBytes : Bytes),
    reps.length = lines.length ∧
    chunks.length = reps.length ∧
    (∀ p ∈ reps.zip lines, RepFor st.table base p.1 p.2) ∧
    (∀ p ∈ reps.zip chunks, RepOctets p.1 p.2) ∧
    refs = reps.filterMap (repRef st.table base) ∧
    let ric := requiredInsertCount refs
    st.blockingOk sid ric ∧
    PrefixOctets st.maxTableCapacity ric base prefixBytes ∧
    bytes = prefixBytes ++ chunks.flatten

/- RFC 9204 §2.1, verbatim:

   An encoder converts a header or trailer section into a series of
   representations by emitting either an indexed or a literal
   representation for each field line in the list; see Section 4.5.
   Indexed representations achieve high compression by replacing the
   literal name and possibly the value with an index to either the
   static or dynamic table.  References to the static table and literal
   representations do not require any dynamic state and never risk head-
   of-line blocking.  References to the dynamic table risk head-of-line
   blocking if the encoder has not received an acknowledgment indicating
   the entry is available at the decoder.

   An encoder MAY insert any entry in the dynamic table it chooses; it
   is not limited to field lines it is compressing.

   QPACK preserves the ordering of field lines within each field
   section.  An encoder MUST emit field representations in the order
   they appear in the input field section.

   QPACK is designed to place the burden of optional state tracking on
   the encoder, resulting in relatively simple decoders.
-/

/- RFC 9204 §4.5, verbatim:

   An encoded field section consists of a prefix and a possibly empty
   sequence of representations defined in this section.  Each
   representation corresponds to a single field line.  These
   representations reference the static table or the dynamic table in a
   particular state, but they do not modify that state.

   Encoded field sections are carried in frames on streams defined by
   the enclosing protocol.
-/

/-- Sections 2.1 and 4.5: permission to send, projecting the reference
witnesses of `EncodedSection`. State transitions must use those same
witnesses, as `EncoderStep.section` does. -/
def EncoderMaySendSection (st : EncoderState) (sid : Nat) (lines : List FieldLine)
    (bytes : Bytes) : Prop := ∃ refs, EncodedSection st sid lines bytes refs

/- RFC 9204 §2.1.1, verbatim:

   Inserting entries into the dynamic table might not be possible if the
   table contains entries that cannot be evicted.

   A dynamic table entry cannot be evicted immediately after insertion,
   even if it has never been referenced.  Once the insertion of a
   dynamic table entry has been acknowledged and there are no
   outstanding references to the entry in unacknowledged
   representations, the entry becomes evictable.  Note that references
   on the encoder stream never preclude the eviction of an entry,
   because those references are guaranteed to be processed before the
   instruction evicting the entry.

   If the dynamic table does not contain enough room for a new entry
   without evicting other entries, and the entries that would be evicted
   are not evictable, the encoder MUST NOT insert that entry into the
   dynamic table (including duplicates of existing entries).  In order
   to avoid this, an encoder that uses the dynamic table has to keep
   track of each dynamic table entry referenced by each field section
   until those representations are acknowledged by the decoder; see
   Section 4.4.1.
-/

/-- The encoder's state after sending a section with references `refs` on
stream `sid`: a section with dynamic references is outstanding until
acknowledged or cancelled (Section 2.1.1). -/
def EncoderState.afterSection (st : EncoderState) (sid : Nat) (refs : List Nat) : EncoderState :=
  let ric := requiredInsertCount refs
  if ric = 0 then st else { st with outstanding := st.outstanding ++ [{ stream := sid, required := ric, references := refs }] }

/-! ## Connection histories (Sections 2 through 5) -/

/- RFC 9204 §2.1, verbatim:

   An encoder converts a header or trailer section into a series of
   representations by emitting either an indexed or a literal
   representation for each field line in the list; see Section 4.5.
   Indexed representations achieve high compression by replacing the
   literal name and possibly the value with an index to either the
   static or dynamic table.  References to the static table and literal
   representations do not require any dynamic state and never risk head-
   of-line blocking.  References to the dynamic table risk head-of-line
   blocking if the encoder has not received an acknowledgment indicating
   the entry is available at the decoder.

   An encoder MAY insert any entry in the dynamic table it chooses; it
   is not limited to field lines it is compressing.

   QPACK preserves the ordering of field lines within each field
   section.  An encoder MUST emit field representations in the order
   they appear in the input field section.

   QPACK is designed to place the burden of optional state tracking on
   the encoder, resulting in relatively simple decoders.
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

/-- Sections 2.1 and 3.2: the initial encoder has an empty table and no
feedback or outstanding references. `EncoderTrace` supplies zero capacity
unless HTTP/3 accepted 0-RTT using a remembered setting. -/
def EncoderState.initial (maxTableCapacity blockedStreams : Nat) : EncoderState :=
  { maxTableCapacity, blockedStreams }

/- RFC 9204 §2.2, verbatim:

   As in HPACK, the decoder processes a series of representations and
   emits the corresponding field sections.  It also processes
   instructions received on the encoder stream that modify the dynamic
   table.  Note that encoded field sections and encoder stream
   instructions arrive on separate streams.  This is unlike HPACK, where
   encoded field sections (header blocks) can contain instructions that
   modify the dynamic table, and there is no dedicated stream of HPACK
   instructions.

   The decoder MUST emit field lines in the order their representations
   appear in the encoded field section.
-/


end Qpack

end
