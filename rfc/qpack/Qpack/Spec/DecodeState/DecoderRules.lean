module

public import Qpack.Spec.DecodeState

section

@[expose] public section

namespace Qpack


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

/- RFC 9204 §5, verbatim:

   QPACK defines two settings for the HTTP/3 SETTINGS frame:

   SETTINGS_QPACK_MAX_TABLE_CAPACITY (0x01):  The default value is zero.
      See Section 3.2 for usage.  This is the equivalent of the
      SETTINGS_HEADER_TABLE_SIZE from HTTP/2.

   SETTINGS_QPACK_BLOCKED_STREAMS (0x07):  The default value is zero.
      See Section 2.1.2.
-/

/- RFC 9114 §7.2.4.2, verbatim:

   For servers, the initial value of each client setting is the default
   value.

   For clients using a 1-RTT QUIC connection, the initial value of each
   server setting is the default value.

   When a 0-RTT QUIC connection is being used, the initial value of each
   server setting is the value used in the previous session.  Clients
   SHOULD store the settings the server provided in the HTTP/3
   connection where resumption information was provided, but they MAY
   opt not to store settings in certain cases (e.g., if the session
   ticket is received before the SETTINGS frame).  A client MUST comply
   with stored settings -- or default values if no values are stored --
   when attempting 0-RTT.
-/

/-- Section 5 and RFC 9114 Section 7.2.4.2: the two QPACK settings of the
server's previous session that a client using 0-RTT starts from. A setting
the server did not send, or the client did not store, has its default value,
zero. -/
structure RememberedSettings where
  maxTableCapacity : Nat := 0
  blockedStreams : Nat := 0
  deriving DecidableEq, Repr

/-- Section 3.2.3: the maximum table capacity an encoder starts from. A client
using 0-RTT (`some remembered`) uses the remembered value of the server's
setting (zero if none was sent before); every other encoder starts from zero
until it processes a SETTINGS frame with a non-zero value. -/
def initialMaxTableCapacity : Option RememberedSettings → Nat
  | some remembered => remembered.maxTableCapacity
  | none => 0

/-- Sections 2.1.2 and 5, RFC 9114 Section 7.2.4.2: the blocked-stream limit an
encoder starts from, before the peer's SETTINGS arrives. Servers and clients on
a 1-RTT connection start from the default, zero; a client using 0-RTT starts
from the value of the previous session (the default if none was stored). -/
def initialBlockedStreams : Option RememberedSettings → Nat
  | some remembered => remembered.blockedStreams
  | none => 0

/- RFC 9204 §3.2.3, verbatim:

   For clients using 0-RTT data in HTTP/3, the server's maximum table
   capacity is the remembered value of the setting or zero if the value
   was not previously sent.  When the client's 0-RTT value of the
   SETTING is zero, the server MAY set it to a non-zero value in its
   SETTINGS frame.  If the remembered value is non-zero, the server MUST
   send the same non-zero value in its SETTINGS frame.  If it specifies
   any other value, or omits SETTINGS_QPACK_MAX_TABLE_CAPACITY from
   SETTINGS, the encoder must treat this as a connection error of type
   QPACK_DECODER_STREAM_ERROR.
-/

/-- Section 3.2.3: what the server's SETTINGS frame may say when the client
used 0-RTT with `remembered` as the server's maximum table capacity. `sent` is
the value in the server's SETTINGS (`none` when the setting is omitted). When
the remembered value is zero, the server may send any value; otherwise it
MUST send the same value. -/
def zeroRttSettingOk (remembered : Nat) (sent : Option Nat) : Prop :=
  remembered = 0 ∨ sent = some remembered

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

/-- Section 3.2.3: an encoder that sees a server break `zeroRttSettingOk`
treats it as a connection error of type QPACK_DECODER_STREAM_ERROR. -/
def zeroRttSettingError : QpackError := ⟨.decoderStreamError, .connection⟩


/-! The dynamic table and its operations are in `QpackDecodeSpec.Table`,
written from RFC 9204 Section 3.2. -/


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

/- RFC 9204 §3.2, verbatim:

   The dynamic table can contain duplicate entries (i.e., entries with
   the same name and same value).  Therefore, duplicate entries MUST NOT
   be treated as an error by the decoder.
-/


/-- Section 2.2.1: stream `sid` is unblocked when the insert count is at least
the Required Insert Count of every section the decoder has started reading on
it. -/
def DecoderState.streamUnblocked (st : DecoderState) (sid : Nat) : Bool :=
  st.blocked.all fun b => b.streamId != sid || decide (b.ric ≤ st.table.insertCount)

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

/-- Resuming stream `sid`: once it is unblocked, its earliest held section is
decoded, with the Required Insert Count and Base read from its prefix when it
arrived (Section 2.2.1). `none` while the stream is still blocked or holds no
section. -/
def resumeSection (lim : Limits) (pol : DecoderPolicy) (st : DecoderState) (sid : Nat) :
    Option SectionOutcome :=
  if st.streamUnblocked sid then
    (st.blocked.find? (·.streamId == sid)).map fun b =>
      decodeBody lim pol st.table b.ric b.base b.rest (isRequestStream sid)
  else none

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

/-- Sections 4.5.2 through 4.5.6: read just a representation's reference,
before reading any literal value. This permits detecting an invalid name
reference even if the following literal is also malformed. -/
def parseRepReference (lim : Limits) : Bytes → Except Fail (Option FieldRef)
  | [] => .error .truncated
  | b :: rest =>
    let x := b.toNat
    let read (n : Nat) (ref : Nat → FieldRef) :=
      match readInt lim .fieldIndex n b rest with
      | .error e => .error e
      | .ok (i, _) => .ok (some (ref i))
    if x ≥ 0x80 then read 6 (if (x / 0x40) % 2 == 1 then .static else .relative)
    else if x ≥ 0x40 then read 4 (if (x / 0x10) % 2 == 1 then .static else .relative)
    else if x ≥ 0x20 then .ok none
    else if x ≥ 0x10 then read 4 .postBase
    else read 3 .postBase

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

/- RFC 9204 §2.2.3, verbatim:

   If the decoder encounters a reference in a field line representation
   to a dynamic table entry that has already been evicted or that has an
   absolute index greater than or equal to the declared Required Insert
   Count (Section 4.5.1), it MUST treat this as a connection error of
   type QPACK_DECOMPRESSION_FAILED.

   If the decoder encounters a reference in an encoder instruction to a
   dynamic table entry that has already been evicted, it MUST treat this
   as a connection error of type QPACK_ENCODER_STREAM_ERROR.
-/

/- RFC 9204 §3.1, verbatim:

   The static table consists of a predefined list of field lines, each
   of which has a fixed index over time.  Its entries are defined in
   Appendix A.

   All entries in the static table have a name and a value.  However,
   values can be empty (that is, have a length of 0).  Each entry is
   identified by a unique index.

   Note that the QPACK static table is indexed from 0, whereas the HPACK
   static table is indexed from 1.

   When the decoder encounters an invalid static table index in a field
   line representation, it MUST treat this as a connection error of type
   QPACK_DECOMPRESSION_FAILED.  If this index is received on the encoder
   stream, this MUST be treated as a connection error of type
   QPACK_ENCODER_STREAM_ERROR.
-/

/-- Sections 2.2.1, 2.2.3 and 3.1: independently detectable reference
faults. While blocked, an insertion that has not arrived is not an invalid
reference; an evicted entry or an index at or past RIC is invalid already.
Static indices can be checked even when the section's prefix is invalid. -/
def referenceFault (t : DynTable) (ricBase : Option (Nat × Nat)) : FieldRef → Option QpackError
  | .static i => if (staticEntry i).isNone then some dfConnection else none
  | .relative i => ricBase.bind fun (ric, base) =>
      if i < base then dynamicFault ric (base - 1 - i) else some dfEither
  | .postBase i => ricBase.bind fun (ric, base) => dynamicFault ric (base + i)
where
  dynamicFault (ric a : Nat) : Option QpackError :=
    if a ≥ ric ∨ (a < t.insertCount ∧ (t.getAbs a).isNone) then some dfConnection else none

/- RFC 9204 §2.2.3, verbatim:

   If the decoder encounters a reference in a field line representation
   to a dynamic table entry that has already been evicted or that has an
   absolute index greater than or equal to the declared Required Insert
   Count (Section 4.5.1), it MUST treat this as a connection error of
   type QPACK_DECOMPRESSION_FAILED.

   If the decoder encounters a reference in an encoder instruction to a
   dynamic table entry that has already been evicted, it MUST treat this
   as a connection error of type QPACK_ENCODER_STREAM_ERROR.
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

/-- Sections 2.2.3, 4.1, 4.5 and 7.4: faults independently established in
the representation sequence. Syntax locates the next representation even
when a previous reference was invalid. No arbitrary byte suffix is treated
as a representation. A malformed literal can prevent locating later fields,
but cannot conceal a fault in its own already parsed name reference. -/
def representationFaults (lim : Limits) (t : DynTable) (ricBase : Option (Nat × Nat))
    (requestStream : Bool) (bytes : Bytes) : List QpackError :=
  go (bytes.length + 1) bytes
where
  go : Nat → Bytes → List QpackError
    | 0, _ => []
    | fuel + 1, bytes =>
      if bytes.isEmpty then [] else
      let headFault := match parseRepReference lim bytes with
        | .ok (some ref) => (referenceFault t ricBase ref).toList
        | _ => []
      match parseRep lim bytes with
      | .error e => headFault ++ [sectionFail e requestStream]
      | .ok (_, rest) => headFault ++ go fuel rest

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

/-- Sections 2.2 and 4.5.1: independent prefix and representation faults.
Parsing the Delta Base is possible even when the encoded RIC is invalid;
checking its literal lengths does not require a valid Base. The ordinary
decoder additionally detects blocked-stream overflow and an excessive RIC
under the selected policy. Those faults are included separately by
`SectionOutcomeAllowed`. -/
def sectionFaults (lim : Limits) (st : DecoderState) (sid : Nat) : Bytes → List QpackError
  | [] => [dfEither]
  | b0 :: r0 =>
    match readInt lim .requiredInsertCount 8 b0 r0 with
    | .error e => [sectionFail e (isRequestStream sid)]
    | .ok (enc, r1) =>
      let ric := decodeRequiredInsertCount st.maxTableCapacity st.table.insertCount enc
      let ricFault := if ric.isNone then [dfConnection] else []
      match r1 with
      | [] => ricFault ++ [dfEither]
      | b1 :: r2 =>
        match readInt lim .deltaBase 7 b1 r2 with
        | .error e => ricFault ++ [sectionFail e (isRequestStream sid)]
        | .ok (delta, rest) =>
          let ricBase := ric.bind fun r =>
            (decodeBase r (b1.toNat ≥ 0x80) delta).map fun base => (r, base)
          let baseFault := if ric.isSome && ricBase.isNone then [dfEither] else []
          ricFault ++ baseFault ++
            representationFaults lim st.table ricBase (isRequestStream sid) rest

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

/- RFC 9204 §6, verbatim:

   The following error codes are defined for HTTP/3 to indicate failures
   of QPACK that prevent the stream or connection from continuing:

   QPACK_DECOMPRESSION_FAILED (0x0200):  The decoder failed to interpret
      an encoded field section and is not able to continue decoding that
      field section.

   QPACK_ENCODER_STREAM_ERROR (0x0201):  The decoder failed to interpret
      an encoder instruction received on the encoder stream.

   QPACK_DECODER_STREAM_ERROR (0x0202):  The encoder failed to interpret
      a decoder instruction received on the decoder stream.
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

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- Sections 2.2, 6 and 7.4; RFC 9114 Section 8: decoder conformance permits
any independently established fault, with that fault's required scope.
Success still requires exactly the specified lines and their order. This
does not infer error precedence from the required order of emitted fields,
or weaken a sole invalid static index into an optional stream error. -/
def SectionOutcomeAllowed (lim : Limits) (pol : DecoderPolicy) (st : DecoderState)
    (sid : Nat) (bytes : Bytes) (result : SectionOutcome) : Prop :=
  match result with
  | .error actual =>
    (∃ expected, decodeSection lim pol st sid bytes = .error expected ∧ expected.allows actual) ∨
    (∃ expected ∈ sectionFaults lim st sid bytes, expected.allows actual)
  | _ => decodeSection lim pol st sid bytes = result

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

/- RFC 9204 §2.2.3, verbatim:

   If the decoder encounters a reference in a field line representation
   to a dynamic table entry that has already been evicted or that has an
   absolute index greater than or equal to the declared Required Insert
   Count (Section 4.5.1), it MUST treat this as a connection error of
   type QPACK_DECOMPRESSION_FAILED.

   If the decoder encounters a reference in an encoder instruction to a
   dynamic table entry that has already been evicted, it MUST treat this
   as a connection error of type QPACK_ENCODER_STREAM_ERROR.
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

/-- Sections 2.2.1, 2.2.3 and 7.4: the same choice of independently
established faults for a body whose RIC and Base have already been read. -/
def BodyOutcomeAllowed (lim : Limits) (pol : DecoderPolicy) (t : DynTable)
    (ric base : Nat) (bytes : Bytes) (requestStream : Bool) (result : SectionOutcome) : Prop :=
  match result with
  | .error actual =>
    (∃ expected, decodeBody lim pol t ric base bytes requestStream = .error expected ∧
      expected.allows actual) ∨
    (∃ expected ∈ representationFaults lim t (some (ric, base)) requestStream bytes,
      expected.allows actual)
  | _ => decodeBody lim pol t ric base bytes requestStream = result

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

/-- Section 2.2.1: resumption uses the earliest held section and the RIC
and Base saved when its prefix arrived. Reconstructing its encoded RIC
against the later insert count could select a different wrap. Competing
fault choices and error escalation remain available after blocking. -/
def ResumeOutcomeAllowed (lim : Limits) (pol : DecoderPolicy) (st : DecoderState)
    (sid : Nat) (result : Option SectionOutcome) : Prop :=
  if st.streamUnblocked sid then
    match st.blocked.find? (·.streamId == sid) with
    | none => result = none
    | some b => ∃ outcome, result = some outcome ∧
        BodyOutcomeAllowed lim pol st.table b.ric b.base b.rest (isRequestStream sid) outcome
  else result = none


/-- The decoder instructions a decoder MUST send (it may send them in any
order and at any time; the RFC sets no deadline).
* A Section Acknowledgment for each decoded section with a non-zero declared
  Required Insert Count (Section 2.2.2.1: "After the decoder finishes
  decoding a field section encoded using representations containing dynamic
  table references, it MUST emit a Section Acknowledgment instruction").
* A Stream Cancellation for each abandoned stream (Sections 2.2.2.2, 4.4.2),
  except that a decoder whose maximum table capacity is zero MAY omit it. -/
def DecoderState.owes (st : DecoderState) : DecoderInstr → Prop
  | .sectionAck sid => ∃ ric, (sid, ric) ∈ st.toAck
  | .streamCancel sid => sid ∈ st.abandoned ∧ st.maxTableCapacity ≠ 0
  | .insertCountIncrement _ => False

/-- A decoder has met its sending obligations when it owes nothing. -/
def DecoderState.settled (st : DecoderState) : Prop :=
  st.toAck = [] ∧ (st.maxTableCapacity = 0 ∨ st.abandoned = [])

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

/- RFC 9204 §4.4.3, verbatim:

   The Insert Count Increment instruction starts with the '00' 2-bit
   pattern, followed by the Increment encoded as a 6-bit prefix integer.
   This instruction increases the Known Received Count (Section 2.1.4)
   by the value of the Increment parameter.  The decoder should send an
   Increment value that increases the Known Received Count to the total
   number of dynamic table insertions and duplications processed so far.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 0 | 0 |     Increment (6+)    |
   +---+---+-----------------------+

                     Figure 11: Insert Count Increment

   An encoder that receives an Increment field equal to zero, or one
   that increases the Known Received Count beyond what the encoder has
   sent, MUST treat this as a connection error of type
   QPACK_DECODER_STREAM_ERROR.
-/

/-- What a decoder may send on its decoder stream.
* Section Acknowledgment for stream `sid`: only for a decoded section with a
  non-zero Required Insert Count not yet acknowledged on that stream
  (anything else is an error at the encoder, Section 4.4.1).
* Stream Cancellation: only for a stream that was reset or whose reading it
  abandoned (Sections 2.2.2.2, 4.4.2). A cancellation tells the encoder that
  every reference on that stream is no longer outstanding, so it is never
  sent for a stream the decoder is still reading.
* Insert Count Increment: non-zero, and never past the decoder's insert
  count (Section 4.4.3: anything else is an error at the encoder). -/
def DecoderMaySend (st : DecoderState) : DecoderInstr → Prop
  | .sectionAck sid => ∃ ric, (sid, ric) ∈ st.toAck
  | .streamCancel sid => sid ∈ st.abandoned
  | .insertCountIncrement k => 1 ≤ k ∧ st.knownReceived + k ≤ st.table.insertCount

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

/- RFC 9204 §4.4.3, verbatim:

   The Insert Count Increment instruction starts with the '00' 2-bit
   pattern, followed by the Increment encoded as a 6-bit prefix integer.
   This instruction increases the Known Received Count (Section 2.1.4)
   by the value of the Increment parameter.  The decoder should send an
   Increment value that increases the Known Received Count to the total
   number of dynamic table insertions and duplications processed so far.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | 0 | 0 |     Increment (6+)    |
   +---+---+-----------------------+

                     Figure 11: Insert Count Increment

   An encoder that receives an Increment field equal to zero, or one
   that increases the Known Received Count beyond what the encoder has
   sent, MUST treat this as a connection error of type
   QPACK_DECODER_STREAM_ERROR.
-/

/-- The decoder's state after sending an instruction. A Section
Acknowledgment acknowledges the earliest unacknowledged section on that
stream and raises the Known Received Count to its RIC if lower
(Section 2.1.4); a Stream Cancellation discharges the cancellation owed for
that stream; an Increment adds to the Known Received Count (Section 4.4.3). -/
def DecoderState.afterSend (st : DecoderState) : DecoderInstr → DecoderState
  | .sectionAck sid =>
    match st.toAck.find? (fun p => p.1 == sid) with
    | some p => { st with
        toAck := st.toAck.erase p
        knownReceived := max st.knownReceived p.2 }
    | none => st
  | .streamCancel sid => { st with abandoned := st.abandoned.erase sid }
  | .insertCountIncrement k => { st with knownReceived := st.knownReceived + k }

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

/-- RFC 9204 section 2.1.2 requires a connection decompression error
whenever the decoder encounters more actually blocked streams than its
advertised limit. This counts distinct stream IDs with a future RIC;
HTTP's independent wait for a PUSH_PROMISE does not count as QPACK blocking. -/
def BlockedLimitError (state : DecoderState) (error : QpackError) : Prop :=
  state.blockedStreams < (blockedStreamIds state.blocked state.table.insertCount).length ∧
    error = dfConnection


end Qpack

end
