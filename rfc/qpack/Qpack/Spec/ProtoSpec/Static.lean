module

public import Huffman.Spec.ProtoSpec
public import Huffman.Spec.ProtoSpec.Strings

section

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


end Qpack

end
