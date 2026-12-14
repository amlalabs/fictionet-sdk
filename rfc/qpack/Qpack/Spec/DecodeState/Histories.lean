module

public import Qpack.Spec.DecodeState
public import Qpack.Spec.DecodeState.DecoderRules
public import Qpack.Spec.DecodeState.Encoder

section

@[expose] public section

namespace Qpack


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

/-- Sections 2.1, 4.3 through 4.5, and 7.1.3: semantic encoder actions.
`insertField` identifies the actual input occurrence being inserted;
`instruction` covers capacity changes and independent speculative inserts,
not insertion on behalf of an input occurrence. This distinction is input
provenance, not a flag the encoder may change to clear a received N bit.
The section event carries its actual ordered input field lines. -/
inductive EncoderEvent where
  | settings (capacity : Option Nat) (blockedStreams : Nat)
  | instruction (i : EncoderInstr) (bytes : Bytes)
  | insertField (line : FieldLine) (i : EncoderInstr) (bytes : Bytes)
  | section (sid : Nat) (lines : List FieldLine) (bytes : Bytes)
  | feedback (bytes : Bytes)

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

/-- Sections 2.1, 3.2 and 4: successful encoder transitions. The sent
section's bytes, source lines, and outstanding references share one witness.
Received feedback is parsed with fixed implementation limits and applied
only when valid. Errors are specified by `processDecoderStream`.
Stream fragments are assembled by that function; a feedback event here is
one complete instruction, preserving decoder-stream order. -/
inductive EncoderStep (lim : Limits) : EncoderState → EncoderEvent → EncoderState → Prop where
  /-- Section 3.2.3: receipt of SETTINGS must preserve a nonzero remembered
  capacity; otherwise it raises `zeroRttSettingError`. SETTINGS framing,
  duplicate settings and other 0-RTT setting restrictions are HTTP/3 rules. -/
  | settings : zeroRttSettingOk st.maxTableCapacity capacity →
      EncoderStep lim st (.settings capacity blockedStreams)
        { st with maxTableCapacity := capacity.getD 0, blockedStreams }
  | instruction : EncoderMaySend st i → EncoderInstrOctets i bytes →
      EncoderStep lim st (.instruction i bytes) (st.afterSend i)
  | insertField : EncoderMayInsertField st line i → EncoderInstrOctets i bytes →
      EncoderStep lim st (.insertField line i bytes) (st.afterSend i)
  | section : EncodedSection st sid lines bytes refs →
      EncoderStep lim st (.section sid lines bytes) (st.afterSection sid refs)
  | feedback : parseDecoderInstr lim bytes = .ok (i, []) →
      applyDecoderInstr st i = some next →
      EncoderStep lim st (.feedback bytes) next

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

/-- Sections 2.2 and 4: decoder events expose the actual section result,
including held sections. `abandon sid` is Section 2.2.2.2's condition: the
endpoint received a reset of stream `sid` before its end or before all its
encoded field sections were processed, or it abandoned reading the stream.
Both are facts of the stream layer, which QPACK does not see; for HTTP/3,
`Http3Spec.QpackBoundary.AbandonFromStream` ties the event to the stream's
reset or this endpoint's abort. -/
inductive DecoderEvent where
  | instruction (bytes : Bytes)
  | section (sid : Nat) (bytes : Bytes) (result : SectionOutcome)
  | resume (sid : Nat) (result : SectionOutcome)
  | abandon (sid : Nat)
  | feedback (i : DecoderInstr) (bytes : Bytes)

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

/-- Sections 2.2, 3.2 and 4: successful decoder transitions bind decoded
outcomes to their input and stream, then account for precisely those outcomes.
Error outcomes cannot continue this successful history; `decodeSection`,
`resumeSection`, and `processEncoderStream` specify their errors. -/
inductive DecoderStep (lim : Limits) (pol : DecoderPolicy) :
    DecoderState → DecoderEvent → DecoderState → Prop where
  | instruction : parseEncoderInstr lim bytes = .ok (i, []) →
      applyEncoderInstr st.maxTableCapacity st.table i = some table →
      DecoderStep lim pol st (.instruction bytes) { st with table }
  | section : decodeSection lim pol st sid bytes = result →
      (∀ e, result ≠ .error e) →
      DecoderStep lim pol st (.section sid bytes result) (st.afterSection sid result)
  | resume : resumeSection lim pol st sid = some result →
      (∀ e, result ≠ .error e) →
      DecoderStep lim pol st (.resume sid result) (st.afterSection sid result)
  | abandon : DecoderStep lim pol st (.abandon sid) (st.onAbandon sid)
  | feedback : DecoderMaySend st i → DecoderInstrOctets i bytes →
      DecoderStep lim pol st (.feedback i bytes) (st.afterSend i)

/- RFC 9204 §2, verbatim:

   Like HPACK, QPACK uses two tables for associating field lines
   ("headers") to indices.  The static table (Section 3.1) is predefined
   and contains common header field lines (some of them with an empty
   value).  The dynamic table (Section 3.2) is built up over the course
   of the connection and can be used by the encoder to index both header
   and trailer field lines in the encoded field sections.

   QPACK defines unidirectional streams for sending instructions from
   encoder to decoder and vice versa.
-/

/-- Sections 2 through 5: compose actual transitions; intermediate states
are consequences of events, not arbitrary parameters of the history. -/
inductive EncoderRun (lim : Limits) :
    EncoderState → List EncoderEvent → EncoderState → Prop where
  | nil : EncoderRun lim st [] st
  | cons : EncoderStep lim st event next → EncoderRun lim next events final →
      EncoderRun lim st (event :: events) final

/- RFC 9204 §2, verbatim:

   Like HPACK, QPACK uses two tables for associating field lines
   ("headers") to indices.  The static table (Section 3.1) is predefined
   and contains common header field lines (some of them with an empty
   value).  The dynamic table (Section 3.2) is built up over the course
   of the connection and can be used by the encoder to index both header
   and trailer field lines in the encoded field sections.

   QPACK defines unidirectional streams for sending instructions from
   encoder to decoder and vice versa.
-/

/-- Sections 2 through 5: decoder histories preserve stream order and all
state changes of the decoder transitions. -/
inductive DecoderRun (lim : Limits) (pol : DecoderPolicy) :
    DecoderState → List DecoderEvent → DecoderState → Prop where
  | nil : DecoderRun lim pol st [] st
  | cons : DecoderStep lim pol st event next → DecoderRun lim pol next events final →
      DecoderRun lim pol st (event :: events) final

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

/- RFC 9114 §7.2.4, verbatim:

   The SETTINGS frame (type=0x04) conveys configuration parameters that
   affect how endpoints communicate, such as preferences and constraints
   on peer behavior.  Individually, a SETTINGS parameter can also be
   referred to as a "setting"; the identifier and value of each setting
   parameter can be referred to as a "setting identifier" and a "setting
   value".

   SETTINGS frames always apply to an entire HTTP/3 connection, never a
   single stream.  A SETTINGS frame MUST be sent as the first frame of
   each control stream (see Section 6.2.1) by each peer, and it MUST NOT
   be sent subsequently.  If an endpoint receives a second SETTINGS
   frame on the control stream, the endpoint MUST respond with a
   connection error of type H3_FRAME_UNEXPECTED.

   SETTINGS frames MUST NOT be sent on any stream other than the control
   stream.  If an endpoint receives a SETTINGS frame on a different
   stream, the endpoint MUST respond with a connection error of type
   H3_FRAME_UNEXPECTED.

   SETTINGS parameters are not negotiated; they describe characteristics
   of the sending peer that can be used by the receiving peer.  However,
   a negotiation can be implied by the use of SETTINGS: each peer uses
   SETTINGS to advertise a set of supported values.  The definition of
   the setting would describe how each peer combines the two sets to
   conclude which choice will be used.  SETTINGS does not provide a
   mechanism to identify when the choice takes effect.

   Different values for the same parameter can be advertised by each
   peer.  For example, a client might be willing to consume a very large
   response field section, while servers are more cautious about request
   size.

   The same setting identifier MUST NOT occur more than once in the
   SETTINGS frame.  A receiver MAY treat the presence of duplicate
   setting identifiers as a connection error of type H3_SETTINGS_ERROR.

   The payload of a SETTINGS frame consists of zero or more parameters.
   Each parameter consists of a setting identifier and a value, both
   encoded as QUIC variable-length integers.

   Setting {
     Identifier (i),
     Value (i),
   }

   SETTINGS Frame {
     Type (i) = 0x04,
     Length (i),
     Setting (..) ...,
   }

                          Figure 7: SETTINGS Frame

   An implementation MUST ignore any parameter with an identifier it
   does not understand.
-/

/-- Section 3.2.3; RFC 9114 Section 7.2.4: SETTINGS is processed once.
This is the enclosing protocol's notification, not an encoder choice. -/
def EncoderEvent.isSettings : EncoderEvent → Bool
  | .settings _ _ => true
  | _ => false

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

/-- Sections 2.1, 2.1.2, 3.2.3 and 5: histories start from the default
settings, zero capacity and zero blocked streams, or for a client using 0-RTT
(`zeroRtt = some remembered`) from the settings remembered from the previous
session (RFC 9114 Section 7.2.4.2). Receipt of SETTINGS is a checked event,
and cannot silently change a remembered nonzero capacity. -/
def EncoderTrace (lim : Limits) (zeroRtt : Option RememberedSettings) (events : List EncoderEvent)
    (final : EncoderState) : Prop :=
  (events.filter EncoderEvent.isSettings).length ≤ 1 ∧
  EncoderRun lim (EncoderState.initial (initialMaxTableCapacity zeroRtt) (initialBlockedStreams zeroRtt))
    events final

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

/-- Sections 2.2 and 3.2: decoder histories also start from the empty state.
This is a finite prefix; required feedback may still be owed. -/
def DecoderTrace (lim : Limits) (pol : DecoderPolicy) (capacity blocked : Nat)
    (events : List DecoderEvent) (final : DecoderState) : Prop :=
  DecoderRun lim pol (DecoderState.initial capacity blocked) events final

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

/-- Sections 2.2.2.1 and 2.2.2.2: a completed successful history must also
discharge every required acknowledgment and cancellation. Merely allowing
feedback transitions does not discharge these obligations. -/
def DecoderTraceComplete (lim : Limits) (pol : DecoderPolicy) (capacity blocked : Nat)
    (events : List DecoderEvent) (final : DecoderState) : Prop :=
  DecoderTrace lim pol capacity blocked events final ∧ final.blocked = [] ∧ final.settled

/- RFC 9204 §2.2, verbatim:

   The decoder MUST emit field lines in the order their representations
   appear in the encoded field section.
-/

/- RFC 9204 §2.2.1, verbatim:

   Upon receipt of an encoded field section, the decoder examines the
   Required Insert Count.  When the Required Insert Count is less than
   or equal to the decoder's Insert Count, the field section can be
   processed immediately.  Otherwise, the stream on which the field
   section was received becomes blocked.
-/

/-- Sections 2.2 and 2.2.1: the encoded field sections a decoder history
received on stream `sid`, in the order they arrived, until the stream is
abandoned (Section 2.2.2.2). -/
def sectionsOn (sid : Nat) : List DecoderEvent → List Bytes
  | [] => []
  | .section s bytes _ :: rest => if s = sid then bytes :: sectionsOn sid rest else sectionsOn sid rest
  | .abandon s :: rest => if s = sid then [] else sectionsOn sid rest
  | _ :: rest => sectionsOn sid rest

/-- Sections 2.2 and 2.2.1: the field lines a decoder history emitted on
stream `sid`, one list per decoded field section, in the order it emitted
them: a section decoded when it arrived, or a held section when its stream
was unblocked, until the stream is abandoned (Section 2.2.2.2). -/
def emittedOn (sid : Nat) : List DecoderEvent → List (List FieldLine)
  | [] => []
  | .section s _ (.decoded _ lines) :: rest =>
    if s = sid then lines :: emittedOn sid rest else emittedOn sid rest
  | .resume s (.decoded _ lines) :: rest =>
    if s = sid then lines :: emittedOn sid rest else emittedOn sid rest
  | .abandon s :: rest => if s = sid then [] else emittedOn sid rest
  | _ :: rest => emittedOn sid rest


def strictPolicy : DecoderPolicy := ⟨true⟩

/-- RFC 9204 Appendix B.2, encoder stream: Set Dynamic Table Capacity 220,
then two inserts with static name references. The decoder's maximum is 220. -/
def b2Encoder : Bytes :=
  [0x3f, 0xbd, 0x01,
   0xc0, 0x0f, 0x77, 0x77, 0x77, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x2e, 0x63,
   0x6f, 0x6d,
   0xc1, 0x0c, 0x2f, 0x73, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x2f, 0x70, 0x61, 0x74, 0x68]

def b2Table : DynTable :=
  ⟨220, 2, [⟨ascii ":path", ascii "/sample/path"⟩, ⟨ascii ":authority", ascii "www.example.com"⟩]⟩

/-- Appendix B.3: Insert with Literal Name `custom-key=custom-value`, then an
Insert Count Increment of 1. -/
def b3Table : DynTable :=
  ⟨220, 3, [⟨ascii "custom-key", ascii "custom-value"⟩, ⟨ascii ":path", ascii "/sample/path"⟩,
    ⟨ascii ":authority", ascii "www.example.com"⟩]⟩

/-- Appendix B.4: Duplicate relative index 2 (absolute 0), then on stream 8 a
section with RIC 4, Base 4, referencing absolute 3, static 1 and absolute 2. -/
def b4Table : DynTable :=
  ⟨220, 4, [⟨ascii ":authority", ascii "www.example.com"⟩, ⟨ascii "custom-key", ascii "custom-value"⟩,
    ⟨ascii ":path", ascii "/sample/path"⟩, ⟨ascii ":authority", ascii "www.example.com"⟩]⟩

/-- Appendix B.5: Insert with Name Reference, dynamic relative index 1
(absolute 2), value `custom-value2`; it evicts absolute 0. -/
def b5Table : DynTable :=
  ⟨220, 5, [⟨ascii "custom-key", ascii "custom-value2"⟩, ⟨ascii ":authority", ascii "www.example.com"⟩,
    ⟨ascii "custom-key", ascii "custom-value"⟩, ⟨ascii ":path", ascii "/sample/path"⟩]⟩

/-! The literal exchange in Appendix B.1 is also checked as a complete
decoder history. The bad history claims that the same bytes decoded no fields. -/

namespace Examples

def literalBytes : Bytes :=
  [0x00, 0x00, 0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d, 0x6c]

def literalResult : SectionOutcome :=
  .decoded 0 [⟨ascii ":path", ascii "/index.html", false⟩]

def literalRun : List DecoderEvent := [.section 0 literalBytes literalResult]

def emptyLiteralRun : List DecoderEvent := [.section 0 literalBytes (.decoded 0 [])]

end Examples



end Qpack

end
