module

public import HuffmanProtoSpec

@[expose] public section

/-
QPACK (RFC 9204), written from the RFC text alone.

Stateful rules named below are in QpackDecodeSpec.State; their public
Qpack names are unchanged.

MUST and MUST NOT requirements

Sections are RFC 9204 unless another RFC is named. The exclusions below apply.
These are names of specification rules, not implementation proof claims.
The critical-stream lifecycle rules live in
`QpackDecodeSpec.Streams`, under the same `Qpack` namespace.

| Section | Mandatory requirement | Definition |
| --- | --- | --- |
| 2.1 | Emit representations in input field order. | `EncodedSection` |
| 2.1.1 | Do not insert or duplicate if eviction would remove an entry that is not evictable. | `EncoderState.evictable`, `EncoderMaySend` |
| 2.1.2 | Keep potentially blocked streams within the advertised limit. | `EncoderState.blockingOk`, `EncodedSection` |
| 2.1.2 | Excess blocked streams require connection QPACK_DECOMPRESSION_FAILED. | `decodeSection`, `resumeSection` |
| 2.2 | Emit decoded fields in representation order. | `decodeLines`, `decodeSection`, `DecoderStep` |
| 2.2.1 | A Required Insert Count below what is needed requires connection QPACK_DECOMPRESSION_FAILED. | `resolveFieldRef`, `decodeLines` |
| 2.2.2.1 | Acknowledge completed sections with dynamic references. | `DecoderState.afterSection`, `DecoderState.owes`, `DecoderTraceComplete` |
| 2.2.3 | Evicted field references or absolute indices at or above Required Insert Count require connection QPACK_DECOMPRESSION_FAILED. | `resolveFieldRef` |
| 2.2.3 | Evicted encoder-instruction references require connection QPACK_ENCODER_STREAM_ERROR. | `applyEncoderInstr`, `processEncoderStream` |
| 3.1 | Invalid static field indices require connection QPACK_DECOMPRESSION_FAILED. | `staticEntry`, `resolveFieldRef` |
| 3.1 | Invalid static encoder-instruction indices require connection QPACK_ENCODER_STREAM_ERROR. | `applyEncoderInstr`, `processEncoderStream` |
| 3.2 | Accept duplicate dynamic entries. | `DynTable.insert`, `applyEncoderInstr` |
| 3.2.2 | Evict only evictable entries. | `EncoderState.evictable`, `EncoderMaySend` |
| 3.2.2 | An entry larger than capacity requires connection QPACK_ENCODER_STREAM_ERROR. | `applyEncoderInstr`, `processEncoderStream` |
| 3.2.3 | Do not set capacity above the advertised maximum. | `EncoderMaySend` |
| 3.2.3 | A nonzero remembered maximum must be repeated in server SETTINGS. | `zeroRttSettingOk`, `zeroRttSettingError`, `EncoderStep` |
| 3.2.3 | Maximum zero forbids insertions and all encoder instructions. | `EncoderMaySend` |
| 4.1.1 | Decode integers through 62 bits. | `Limits.value_floor`, `Limits.octets_floor`, `readInt` |
| 4.2 | Initiate at most one encoder and one decoder stream. | `EndpointStreamActionsOk` |
| 4.2 | A second stream of either type requires connection H3_STREAM_CREATION_ERROR. | `onCriticalStreamOpened` |
| 4.2 | Do not close either local critical stream or request peer closure. | `EndpointStreamActionsOk` |
| 4.2 | Critical-stream closure requires connection H3_CLOSED_CRITICAL_STREAM. | `onCriticalStreamClosed` |
| 4.2 | Allow both peer critical streams even when settings prevent their use. | `onCriticalStreamOpened` |
| 4.3.1 | Capacity cannot exceed the maximum; excess receipt requires connection QPACK_ENCODER_STREAM_ERROR. | `EncoderMaySend`, `applyEncoderInstr`, `processEncoderStream` |
| 4.3.1 | Capacity reduction cannot evict entries that are not evictable. | `EncoderMaySend` |
| 4.4.1 | An acknowledgment with no unacknowledged nonzero section requires connection QPACK_DECODER_STREAM_ERROR. | `applyDecoderInstr`, `processDecoderStream` |
| 4.4.3 | Zero increment or an increment beyond sent insertions requires connection QPACK_DECODER_STREAM_ERROR. | `applyDecoderInstr`, `processDecoderStream` |
| 4.5.1.1 | An impossible encoded Required Insert Count requires connection QPACK_DECOMPRESSION_FAILED. | `decodeRequiredInsertCount`, `decodeSection` |
| 4.5.1.2 | Base cannot be negative; reject Sign one when Required Insert Count is at most Delta Base. | `decodeBase`, `decodeSection`, `PrefixOctets` |
| 4.5.4 | A field marked never-indexed stays literal, including forwarding a received marked field. | `RepFor`, `EncodedSection`, `EncoderMayInsertField` |
| 7.1.3 | Do not re-encode a never-indexed literal as indexed; QPACK forwarding retains a literal with the N bit set. | `RepFor`, `EncodedSection`, `EncoderMayInsertField` |
| 7.4 | An over-limit value on a request stream requires stream QPACK_DECOMPRESSION_FAILED; on encoder or decoder streams it requires the appropriate connection error. | `sectionFail`, `processEncoderStream`, `processDecoderStream`, `QpackError.allows` |
| RFC 7541 5.1 | Integer value or octet length beyond implementation limits requires a decoding error. | `readInt`, `sectionFail`, `processEncoderStream`, `processDecoderStream` |
| RFC 7541 5.2 | Huffman padding is at most seven bits and an EOS prefix; reject longer or incorrect padding and a decoded EOS symbol. | `huffmanDecode`, `readStr` |

This file states the QPACK wire format and its rules: which byte strings are
valid encoder instructions, decoder instructions and encoded field sections;
what each one means; which inputs a decoder must reject and with which error;
and what an encoder is allowed to send. It imports no translation and no
implementation.

QPACK reuses two primitives from HPACK (RFC 7541): prefixed integers (RFC 7541
Section 5.1) and string literals with the optional Huffman code (RFC 7541
Section 5.2 and Appendix B). Their meaning comes from the shared specs, which
import no implementation either: the integer continuation encoder and reader
from the prefix-int spec (`PrefixIntProtoSpec`), and the Huffman code, its
encoder and its acceptance relation from the Huffman spec
(`HuffmanProtoSpec`). What is QPACK's own is stated here: the per-use integer
limits with the 62-bit floor, where each pattern's bits sit above a prefix,
the N-bit prefix string literal, and how each failure maps to a QPACK error.
The static table is RFC 9204 Appendix A, entry for entry.

Scope: the mandatory QPACK wire and state rules inside an HTTP/3 stack.

* Section 3: the static table, the dynamic table (size, capacity, eviction,
  absolute, relative and post-Base indexing).
* Section 4.1: prefixed integers (with the 62-bit decoding floor) and N-bit
  prefix string literals, Huffman included.
* Section 4.2: the two stream types; the receiver's errors for a second
  stream and for closure; and the endpoint's own obligations
  (`EndpointStreamActionsOk`): at most one stream of each type, never closing
  its own, never asking the peer to close the peer's.
* Section 4.3: all four encoder instructions, their decoding, their effect,
  their errors, and what an encoder may send (capacity limit, evictability,
  no instructions when the maximum capacity is zero).
* Section 4.4: all three decoder instructions, their decoding, their effect on
  the encoder, their errors, and what a decoder may and must send.
* Section 4.5: the encoded field section prefix (Required Insert Count
  encoding and the RFC's reconstruction algorithm, Base with its sign rule),
  all five field line representations, the N bit, and which representations
  an encoder may use for a field line.
* Sections 2.1.2 and 2.2.1: blocked streams on both sides; the "Required
  Insert Count larger than needed" MAY, as a decoder policy flag.
* Sections 2.1.4, 2.2.2 and 2.2.3: Known Received Count, acknowledgments,
  cancellations, invalid references.
* Section 3.2.3: the 0-RTT rule for SETTINGS_QPACK_MAX_TABLE_CAPACITY.
* Section 5: the two settings and their defaults.
* Section 6: the three error codes, and the stream or connection scope of
  each error where the RFC states one.
* Sections 4.5.4 and 7.1.3: a never-indexed field line must stay a literal
  with the N bit set. Insertion of an application field line is checked
  against that very line, separately from independent speculative inserts
  (Section 2.1), not against a history of matching names and values.
* Section 2.2.1: a stream stays blocked until the insert count reaches the
  Required Insert Count of every section started on it, so sections on one
  stream decode in order (`decodeSection`, `resumeSection`).
* Sections 2.2.2.1, 2.2.2.2: the acknowledgments and cancellations a decoder
  must send (`DecoderState.owes`), cancellations only for streams it reset or
  abandoned.
* Section 7.4 and RFC 7541 Section 5.1: implementation limits on integers and
  string lengths, as decoder parameters with the floors the RFC requires.

Left out, with the reason for each:

* Section 2.1.3 (flow-control deadlocks): a SHOULD NOT about QUIC
  flow-control credit, which is transport state that QPACK's wire format and
  tables do not carry. It belongs to the HTTP/3 stream layer's spec.
* Section 2.2.1, "encoded field section data SHOULD remain in the blocked
  stream's flow-control window": also QUIC flow-control state.
* Section 2.1.1.1 (draining index) and Appendix C (sample encoder): the RFC
  marks both as encoder preference and examples, with no requirement in them.
* Section 2.2.2.3 and 4.4.3, "the decoder should send an Increment value that
  increases the Known Received Count to the total number of ... insertions":
  lowercase guidance on timing and amount; what is required (non-zero,
  never past the insert count) is stated.
* Sections 7.1.1, 7.1.2, 7.2 and 7.3: security discussion with no wire rule.
* Section 7.1.3, re-encoding with HPACK: that rule constrains an HPACK
  encoder and belongs to the HPACK spec.
* What makes a field name or value valid HTTP (RFC 9110 and RFC 9114
  Section 4.2): QPACK carries any octets as names and values; HTTP/3 rejects
  malformed fields after QPACK decoding. That check belongs to the HTTP/3 spec.
* The HTTP/3 frames that carry encoded field sections (HEADERS,
  PUSH_PROMISE): framing is RFC 9114. The input here is just the encoded
  field section: the HEADERS payload, or the PUSH_PROMISE payload after its
  Push ID (RFC 9114 Sections 7.2.2 and 7.2.5).

Choices the RFC leaves open are stated as choices:

* Integer and string limits: `Limits`, with the floor of 62-bit integers
  (Section 4.1.1) and with a separate limit per integer use (RFC 7541
  Section 5.1 allows that).
* Whether a decoder rejects a Required Insert Count larger than needed
  (Section 2.2.1, MAY): `DecoderPolicy.rejectExcessRequiredInsertCount`.
* Huffman or not, for every string an encoder sends: a free Boolean per string.
* Zero extension of prefixed integers (RFC 7541 Section 5.1). The `encode`
  functions provide shortest encodings; the `Octets` predicates allow every
  encoding of the stated value, including nonminimal encodings.
* The Base of a field section that references entries (any value that makes
  the references expressible), and any Base at all when there are none.
* Which representation the encoder uses for a field line (any one that
  represents it, subject to the N bit rule), and whether it sets the N bit on
  a literal.
* Stream versus connection scope where the RFC states neither: `Scope.either`.

The parsing functions choose a deterministic detection order. Section 2.2
requires output field order, not an order for detecting competing faults.
`SectionOutcomeAllowed` permits independently established faults in other
orders. Error scope is interpreted by `QpackError.allows`, including HTTP/3's
permission to escalate a stream error to a connection error.

State update helpers are not permissions to change state. `EncoderStep`
and `DecoderStep` bind them to the actual input and output bytes, and the
trace predicates start with empty tables and no invented acknowledgments.
-/

namespace Qpack

/-! ## Bytes -/

abbrev Bytes := List UInt8

/-- The octets of an ASCII string. Every name and value in Appendix A is
ASCII, so one octet per character. -/
def ascii (s : String) : Bytes := s.toList.map (fun c => c.toNat.toUInt8)

/-! ## Error codes and settings (Sections 4.2, 5, 6) -/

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

/-- Error codes QPACK raises. The QPACK codes are Section 6; the two HTTP/3
codes are the ones Section 4.2 names for the encoder and decoder streams. -/
inductive ErrorCode where
  /-- QPACK_DECOMPRESSION_FAILED (0x0200): the decoder failed to interpret an
  encoded field section. -/
  | decompressionFailed
  /-- QPACK_ENCODER_STREAM_ERROR (0x0201): the decoder failed to interpret an
  encoder instruction. -/
  | encoderStreamError
  /-- QPACK_DECODER_STREAM_ERROR (0x0202): the encoder failed to interpret a
  decoder instruction. -/
  | decoderStreamError
  /-- H3_STREAM_CREATION_ERROR (RFC 9114 Section 8.1): a second encoder or
  decoder stream (Section 4.2). -/
  | h3StreamCreationError
  /-- H3_CLOSED_CRITICAL_STREAM (RFC 9114 Section 8.1): an encoder or
  decoder stream was closed (Section 4.2). -/
  | h3ClosedCriticalStream
  deriving DecidableEq, Repr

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

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

/-- The code points (Section 6; RFC 9114 Section 8.1). -/
def ErrorCode.value : ErrorCode → Nat
  | .decompressionFailed => 0x0200
  | .encoderStreamError => 0x0201
  | .decoderStreamError => 0x0202
  | .h3StreamCreationError => 0x0103
  | .h3ClosedCriticalStream => 0x0104

/-- Whether the error closes the connection or only the stream. `either` is
used where the RFC names the error code but not its scope. -/
inductive Scope where
  | connection
  | stream
  | either
  deriving DecidableEq, Repr

structure QpackError where
  code : ErrorCode
  scope : Scope
  deriving DecidableEq, Repr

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

/-- Sections 6 and 7.4; RFC 9114 Section 8: an implementation reports a
concrete stream or connection error, with the required code. HTTP/3 permits
escalating a stream error to a connection error. -/
def QpackError.allows (spec e : QpackError) : Prop :=
  e.code = spec.code ∧ e.scope ≠ .either ∧
    (spec.scope = .either ∨ e.scope = spec.scope ∨
      (spec.scope = .stream ∧ e.scope = .connection))

/- RFC 9204 §5, verbatim:

   QPACK defines two settings for the HTTP/3 SETTINGS frame:

   SETTINGS_QPACK_MAX_TABLE_CAPACITY (0x01):  The default value is zero.
      See Section 3.2 for usage.  This is the equivalent of the
      SETTINGS_HEADER_TABLE_SIZE from HTTP/2.

   SETTINGS_QPACK_BLOCKED_STREAMS (0x07):  The default value is zero.
      See Section 2.1.2.
-/

/-- Section 5: SETTINGS_QPACK_MAX_TABLE_CAPACITY. -/
def settingsQpackMaxTableCapacity : Nat := 0x01
/- RFC 9204 §5, verbatim:

   QPACK defines two settings for the HTTP/3 SETTINGS frame:

   SETTINGS_QPACK_MAX_TABLE_CAPACITY (0x01):  The default value is zero.
      See Section 3.2 for usage.  This is the equivalent of the
      SETTINGS_HEADER_TABLE_SIZE from HTTP/2.

   SETTINGS_QPACK_BLOCKED_STREAMS (0x07):  The default value is zero.
      See Section 2.1.2.
-/

/-- Section 5: SETTINGS_QPACK_BLOCKED_STREAMS. -/
def settingsQpackBlockedStreams : Nat := 0x07
/- RFC 9204 §5, verbatim:

   QPACK defines two settings for the HTTP/3 SETTINGS frame:

   SETTINGS_QPACK_MAX_TABLE_CAPACITY (0x01):  The default value is zero.
      See Section 3.2 for usage.  This is the equivalent of the
      SETTINGS_HEADER_TABLE_SIZE from HTTP/2.

   SETTINGS_QPACK_BLOCKED_STREAMS (0x07):  The default value is zero.
      See Section 2.1.2.
-/

/-- Section 5: the default value of both settings is zero. -/
def settingDefault : Nat := 0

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

/-- Section 4.2: unidirectional stream types. -/
def encoderStreamType : Nat := 0x02
def decoderStreamType : Nat := 0x03

/-! ## Static table (Section 3.1, Appendix A) -/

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


/-- A table entry: a field name and a field value, both octet strings. -/
structure Entry where
  name : Bytes
  value : Bytes
  deriving DecidableEq, Repr

/- RFC 9204 §3.2.1, verbatim:

   The size of the dynamic table is the sum of the size of its entries.

   The size of an entry is the sum of its name's length in bytes, its
   value's length in bytes, and 32 additional bytes.  The size of an
   entry is calculated using the length of its name and value without
   Huffman encoding applied.
-/

/-- Section 3.2.1: the size of an entry is the length of its name plus the
length of its value plus 32, without Huffman encoding. -/
def Entry.size (e : Entry) : Nat := e.name.length + e.value.length + 32

def se (n v : String) : Entry := ⟨ascii n, ascii v⟩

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

/-- Appendix A, indexed from 0 (Section 3.1). -/
def staticTable : List Entry := [
  se ":authority" "",
  se ":path" "/",
  se "age" "0",
  se "content-disposition" "",
  se "content-length" "0",
  se "cookie" "",
  se "date" "",
  se "etag" "",
  se "if-modified-since" "",
  se "if-none-match" "",
  se "last-modified" "",
  se "link" "",
  se "location" "",
  se "referer" "",
  se "set-cookie" "",
  se ":method" "CONNECT",
  se ":method" "DELETE",
  se ":method" "GET",
  se ":method" "HEAD",
  se ":method" "OPTIONS",
  se ":method" "POST",
  se ":method" "PUT",
  se ":scheme" "http",
  se ":scheme" "https",
  se ":status" "103",
  se ":status" "200",
  se ":status" "304",
  se ":status" "404",
  se ":status" "503",
  se "accept" "*/*",
  se "accept" "application/dns-message",
  se "accept-encoding" "gzip, deflate, br",
  se "accept-ranges" "bytes",
  se "access-control-allow-headers" "cache-control",
  se "access-control-allow-headers" "content-type",
  se "access-control-allow-origin" "*",
  se "cache-control" "max-age=0",
  se "cache-control" "max-age=2592000",
  se "cache-control" "max-age=604800",
  se "cache-control" "no-cache",
  se "cache-control" "no-store",
  se "cache-control" "public, max-age=31536000",
  se "content-encoding" "br",
  se "content-encoding" "gzip",
  se "content-type" "application/dns-message",
  se "content-type" "application/javascript",
  se "content-type" "application/json",
  se "content-type" "application/x-www-form-urlencoded",
  se "content-type" "image/gif",
  se "content-type" "image/jpeg",
  se "content-type" "image/png",
  se "content-type" "text/css",
  se "content-type" "text/html; charset=utf-8",
  se "content-type" "text/plain",
  se "content-type" "text/plain;charset=utf-8",
  se "range" "bytes=0-",
  se "strict-transport-security" "max-age=31536000",
  se "strict-transport-security" "max-age=31536000; includesubdomains",
  se "strict-transport-security" "max-age=31536000; includesubdomains; preload",
  se "vary" "accept-encoding",
  se "vary" "origin",
  se "x-content-type-options" "nosniff",
  se "x-xss-protection" "1; mode=block",
  se ":status" "100",
  se ":status" "204",
  se ":status" "206",
  se ":status" "302",
  se ":status" "400",
  se ":status" "403",
  se ":status" "421",
  se ":status" "425",
  se ":status" "500",
  se "accept-language" "",
  se "access-control-allow-credentials" "FALSE",
  se "access-control-allow-credentials" "TRUE",
  se "access-control-allow-headers" "*",
  se "access-control-allow-methods" "get",
  se "access-control-allow-methods" "get, post, options",
  se "access-control-allow-methods" "options",
  se "access-control-expose-headers" "content-length",
  se "access-control-request-headers" "content-type",
  se "access-control-request-method" "get",
  se "access-control-request-method" "post",
  se "alt-svc" "clear",
  se "authorization" "",
  se "content-security-policy" "script-src 'none'; object-src 'none'; base-uri 'none'",
  se "early-data" "1",
  se "expect-ct" "",
  se "forwarded" "",
  se "if-range" "",
  se "origin" "",
  se "purpose" "prefetch",
  se "server" "",
  se "timing-allow-origin" "*",
  se "upgrade-insecure-requests" "1",
  se "user-agent" "",
  se "x-forwarded-for" "",
  se "x-frame-options" "deny",
  se "x-frame-options" "sameorigin"
]

/-- Appendix A has 99 entries, indices 0 to 98. -/
theorem staticTable_length : staticTable.length = 99 := by decide +kernel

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

/-- Section 3.1: a static index is valid exactly when it names an entry. -/
def staticEntry (i : Nat) : Option Entry := staticTable[i]?

/-! ## Huffman code (RFC 7541 Section 5.2 and Appendix B)

RFC 9204 Section 4.1.2 uses the HPACK Huffman code unchanged. The code table,
the bits of each code, the packing into octets, the encoder and the
acceptance relation are the Huffman spec's (`Fictionet.Spec.Huffman`); the
names below are QPACK's handles on them, the Huffman spec's reference
decoder (`huffmanDecode`) included. This file proves that the decoder
decides the shared relation (`huffmanDecode_iff`). -/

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



Peon & Ruellan               Standards Track                   [Page 13]

RFC 7541                          HPACK                         May 2015


   String Data:  The encoded data of the string literal.  If H is '0',
      then the encoded data is the raw octets of the string literal.  If
      H is '1', then the encoded data is the Huffman encoding of the
      string literal.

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


/-- RFC 7541 Appendix B: for each symbol 0..256, its code (as a number, most
significant bit first) and its length in bits. Symbol 256 is EOS. The Huffman
spec's table. -/
abbrev huffmanCode : List (Nat × Nat) := Fictionet.Spec.Huffman.codeTable

theorem huffmanCode_length : huffmanCode.length = 257 := Fictionet.Spec.Huffman.codeTable_length

/-- The `len` bits of `code`, most significant first. -/
abbrev codeBits (code len : Nat) : List Bool := Fictionet.Spec.Huffman.bitsOf code len

/-- The code of one octet (symbols 0..255; EOS is never the code of an octet). -/
def symbolBits (b : UInt8) : List Bool :=
  Fictionet.Spec.Huffman.symBits (Fictionet.Spec.Huffman.octetSym b)

/-- The bits of the EOS code (symbol 256): thirty ones. -/
def eosBits : List Bool := Fictionet.Spec.Huffman.symBits Fictionet.Spec.Huffman.eos

/-- Groups of eight bits as octets (the input length is a multiple of 8). -/
abbrev packBits (bs : List Bool) : Bytes := Fictionet.Spec.Huffman.bitsToOctets bs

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



Peon & Ruellan               Standards Track                   [Page 13]

RFC 7541                          HPACK                         May 2015


   String Data:  The encoded data of the string literal.  If H is '0',
      then the encoded data is the raw octets of the string literal.  If
      H is '1', then the encoded data is the Huffman encoding of the
      string literal.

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

/-- RFC 7541 Section 5.2: the Huffman encoding of a string is the bitwise
concatenation of the codes of its octets, padded up to the next octet
boundary with the most significant bits of the EOS code (so fewer than eight
bits of padding, all ones). The Huffman spec's reference encoder. -/
abbrev huffmanEncode (s : Bytes) : Bytes := Fictionet.Spec.Huffman.encodeHuffman s

/-- RFC 7541 Appendix B, used by RFC 9204 section 4.1.2: every character
code has at most thirty bits. This bound derives parser storage from advertised
decoded capacity, rather than imposing an unrelated string limit on the peer. -/
theorem symbolBits_bound (byte : UInt8) : (symbolBits byte).length ≤ 30 := by
  have table : (List.finRange 257).all
      (fun s => decide ((Fictionet.Spec.Huffman.code s).2 ≤ 30)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at table
  simp only [symbolBits, Fictionet.Spec.Huffman.symBits, Fictionet.Spec.Huffman.length_bitsOf]
  exact table _

private theorem bitsToOctets_length : ∀ bits : List Bool,
    (Fictionet.Spec.Huffman.bitsToOctets bits).length ≤ bits.length
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest => by
    have tail := bitsToOctets_length rest
    simp only [Fictionet.Spec.Huffman.bitsToOctets, List.length_cons] at tail ⊢
    omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] => by simp [Fictionet.Spec.Huffman.bitsToOctets]

theorem packBits_bound (bits : List Bool) : (packBits bits).length ≤ bits.length :=
  bitsToOctets_length bits

/-- A conservative byte bound, sufficient for capacity-compatible parsing.
The proof deliberately includes padding and works for the empty string. No
compression ratio or shortest encoding is assumed. -/
theorem huffmanEncode_bound (bytes : Bytes) :
    (huffmanEncode bytes).length ≤ 30 * bytes.length + 7 := by
  have symbols : (Fictionet.Spec.Huffman.huffBits bytes).length ≤ 30 * bytes.length := by
    induction bytes with
    | nil => simp [Fictionet.Spec.Huffman.huffBits, Fictionet.Spec.Huffman.symsBits]
    | cons byte rest ih =>
      have one := symbolBits_bound byte
      simp only [symbolBits] at one
      simp only [Fictionet.Spec.Huffman.huffBits, Fictionet.Spec.Huffman.symsBits, List.map_cons,
        List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  have padding := Nat.mod_lt (8 - (Fictionet.Spec.Huffman.huffBits bytes).length % 8)
    (by decide : 0 < 8)
  unfold huffmanEncode Fictionet.Spec.Huffman.encodeHuffman
  apply Nat.le_trans (packBits_bound _)
  simp only [List.length_append, List.length_take, Fictionet.Spec.Huffman.padLen]
  omega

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



Peon & Ruellan               Standards Track                   [Page 13]

RFC 7541                          HPACK                         May 2015


   String Data:  The encoded data of the string literal.  If H is '0',
      then the encoded data is the raw octets of the string literal.  If
      H is '1', then the encoded data is the Huffman encoding of the
      string literal.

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

/-- RFC 7541 Section 5.2, decoding side: Huffman-encoded data `d` decodes to
`s`, the Huffman spec's relation. The data is the codes of the octets of `s`
followed by at most seven bits of padding that are a prefix of EOS; the three
decoding errors of Section 5.2 (padding longer than 7 bits, padding that is
not a prefix of EOS, a string containing EOS) are the data that decodes to no
octet string. Exactly the data the encoder writes for `s`
(`Fictionet.Spec.Huffman.huffmanDecodesTo_iff_encodeHuffman`). -/
abbrev HuffmanDecodes (d s : Bytes) : Prop := Fictionet.Spec.Huffman.HuffmanDecodesTo d s

/-- The bits of an octet string, most significant first. -/
abbrev bytesBits (d : Bytes) : List Bool := Fictionet.Spec.Huffman.octetsBits d

/-- One step of reading codes: the octet whose code starts `bits` (the
Huffman spec's `matchOctet`). -/
abbrev matchSymbol (bits : List Bool) : Option (UInt8 × List Bool) :=
  Fictionet.Spec.Huffman.matchOctet bits

/-- Reads codes from the front of `bits` for as long as one matches (the
Huffman spec's `readOctets`). -/
abbrev readSymbols (fuel : Nat) (bits : List Bool) : Bytes :=
  Fictionet.Spec.Huffman.readOctets fuel bits

/-- Huffman decoding, the Huffman spec's reference decoder. The candidate is
read code by code; it is accepted only if its encoding is exactly `d`, so
`huffmanDecode d = some s` implies `huffmanEncode s = d`
(see `huffmanDecode_sound`). -/
abbrev huffmanDecode (d : Bytes) : Option Bytes := Fictionet.Spec.Huffman.huffmanDecode d

theorem huffmanDecode_sound (d s : Bytes) (h : huffmanDecode d = some s) :
    huffmanEncode s = d :=
  Fictionet.Spec.Huffman.huffmanDecode_sound d s h

/-! ### The reference decoder decides the shared relation

`huffmanDecode` reads codes greedily and accepts the candidate only if the
shared encoder writes exactly the data back. Because the code is prefix-free
and no octet's code is a prefix of valid padding, the greedy reading finds
the decoded string whenever there is one, so the decoder accepts exactly the
data the Huffman spec's relation allows (RFC 7541 Section 5.2). The proofs
are the Huffman spec's. -/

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



Peon & Ruellan               Standards Track                   [Page 13]

RFC 7541                          HPACK                         May 2015


   String Data:  The encoded data of the string literal.  If H is '0',
      then the encoded data is the raw octets of the string literal.  If
      H is '1', then the encoded data is the Huffman encoding of the
      string literal.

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


/-- An octet's code followed by any bits reads as that octet. -/
theorem matchSymbol_code (b : UInt8) (rest : List Bool) :
    matchSymbol (symbolBits b ++ rest) = some (b, rest) :=
  Fictionet.Spec.Huffman.matchOctet_code b rest

/-- Valid padding starts with no octet's code. -/
theorem matchSymbol_padding {p : List Bool} (hp : Fictionet.Spec.Huffman.ValidPadding p) :
    matchSymbol p = none :=
  Fictionet.Spec.Huffman.matchOctet_padding hp

/-- The codes of an octet string followed by valid padding read back as the
string. -/
theorem readSymbols_huffBits (s : Bytes) (p : List Bool) (fuel : Nat)
    (hp : Fictionet.Spec.Huffman.ValidPadding p) (hs : s.length ≤ fuel) :
    readSymbols fuel (Fictionet.Spec.Huffman.huffBits s ++ p) = s :=
  Fictionet.Spec.Huffman.readOctets_huffBits s p fuel hp hs

/-- RFC 7541 Section 5.2: the reference decoder accepts exactly the data the
shared relation allows, and returns its decoded octets. -/
theorem huffmanDecode_iff (d s : Bytes) : huffmanDecode d = some s ↔ HuffmanDecodes d s :=
  Fictionet.Spec.Huffman.huffmanDecode_iff d s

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

/-- With `hi` above the prefix, `intEncode` is the prefix-int RFC encoder
with flag bits `hi / 2^n`. -/
theorem intEncode_rfcEncode (N : PrefixInt.PrefixSize) (hi v : Nat) (aligned : hi % 2 ^ N.n = 0) :
    intEncode N.n hi v = PrefixInt.rfcEncode N (hi / 2 ^ N.n) v := by
  unfold intEncode PrefixInt.rfcEncode PrefixInt.PrefixSize.maxPrefix
  rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)]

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
limits can be set for each of the different uses of integers." -/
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

theorem Limits.string_budget (limits : Limits) (budget : Nat) :
    budget ≤ (limits.withStringBudget budget).maxStringLength := Nat.le_max_right _ _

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

theorem Limits.string_budget_covers (limits : Limits) (budget : Nat) :
    (limits.withStringBudget budget).CoversField budget := limits.string_budget budget

/- RFC 9204 §2.1.3, verbatim:

   To avoid these deadlocks, an encoder SHOULD NOT write an instruction
   unless sufficient stream and connection flow-control credit is
   available for the entire instruction.
-/

/-- Section 2.1.3: "an encoder SHOULD NOT write an instruction unless sufficient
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

theorem Limits.huffman_budget (limits : Limits) {capacity : Nat} {bytes : Bytes}
    (fits : bytes.length ≤ capacity) :
    (huffmanEncode bytes).length ≤ (limits.withStringBudget (30 * capacity + 7)).maxStringLength := by
  have encoded := huffmanEncode_bound bytes
  have budget := limits.string_budget (30 * capacity + 7)
  omega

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

theorem readIntCont_nil (lim : Limits) (u : IntUse) (acc m count : Nat) :
    readIntCont lim u acc m count [] = .error .truncated := rfl

/-- One continuation octet, as the RFC 7541 Section 5.1 pseudocode reads it. -/
theorem readIntCont_cons (lim : Limits) (u : IntUse) (acc m count : Nat) (b : UInt8) (bs : Bytes) :
    readIntCont lim u acc m count (b :: bs) =
      let count := count + 1
      let acc := acc + (b.toNat % 128) * 2 ^ m
      if count > lim.maxOctets u ∨ acc > lim.maxValue u then .error .overLimit
      else if b.toNat ≥ 128 then readIntCont lim u acc (m + 7) count bs
      else .ok (acc, bs) := by
  rw [readIntCont, PrefixInt.readCont_cons]
  dsimp only
  by_cases over : lim.maxOctets u + 1 < count + 1 + 1 ∨
      lim.maxValue u < acc + b.toNat % 128 * 2 ^ m
  · have shared : (lim.forUse u).maxOctets < count + 1 + 1 ∨
        (lim.forUse u).maxValue < acc + PrefixInt.contBits b * 2 ^ m := over
    have here : count + 1 > lim.maxOctets u ∨ acc + b.toNat % 128 * 2 ^ m > lim.maxValue u := by
      omega
    rw [ite_eq_left shared, ite_eq_left here]
  · have shared : ¬ ((lim.forUse u).maxOctets < count + 1 + 1 ∨
        (lim.forUse u).maxValue < acc + PrefixInt.contBits b * 2 ^ m) := over
    have here : ¬ (count + 1 > lim.maxOctets u ∨
        acc + b.toNat % 128 * 2 ^ m > lim.maxValue u) := by
      omega
    rw [ite_eq_right shared, ite_eq_right here]
    by_cases flag : b.toNat ≥ 128
    · have flag' : PrefixInt.contFlag b = true := by simpa [PrefixInt.contFlag] using flag
      rw [ite_eq_left flag', ite_eq_left flag]
      rfl
    · have flag' : ¬ PrefixInt.contFlag b = true := by simpa [PrefixInt.contFlag] using flag
      rw [ite_eq_right flag', ite_eq_right flag]
      rfl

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

example : parseEncoderInstr ({ floorLimits with maxStringLength := 0 }.withStringBudget 34)
    [0x41, 120, 1, 121] = .ok (.insertLiteral [120] [121], []) := by decide +kernel

example : parseEncoderInstr { floorLimits with maxStringLength := 0 }
    [0x41, 120, 1, 121] = .error .overLimit := by decide +kernel

example : (huffmanEncode [255, 0, 255]).length ≤ 30 * 3 + 7 := huffmanEncode_bound _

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

/-! ### Checks -/

/-- RFC 9204 Appendix B.1: the section is the prefix with Required Insert
Count 0 and Base 0, then one literal with static name reference 1. -/
example : readSection floorLimits
    [0x00, 0x00, 0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d, 0x6c] =
    .ok (⟨0, false, 0⟩, [.literalRef false (.static 1) (ascii "/index.html")]) := by
  decide +kernel

/-- The B.1 section is one the writer may produce for maximum capacity 0,
Required Insert Count 0 and Base 0. -/
example : SectionOctets 0 0 0 [.literalRef false (.static 1) (ascii "/index.html")]
    [0x00, 0x00, 0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d, 0x6c] := by
  refine ⟨[0x00, 0x00], [0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d,
    0x6c], ⟨floorLimits, 0x00, [0x00], 0, [0x00], 0x00, [], 0, ?_⟩, ?_, rfl⟩
  · refine ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩
  · have h := RepsOctets.cons (r := .literalRef false (.static 1) (ascii "/index.html"))
      (bytes := [0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d, 0x6c])
      ⟨floorLimits, by decide +kernel⟩ RepsOctets.nil
    simpa using h

end Qpack
