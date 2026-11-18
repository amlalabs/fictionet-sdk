import HuffmanProtoSpec

/-
QPACK (RFC 9204), written from the RFC text alone.

Stateful rules named below are in Http3EngineSpec.QpackState; their public
Qpack names are unchanged.

MUST and MUST NOT requirements

Sections are RFC 9204 unless another RFC is named. The exclusions below apply.
These are names of specification rules, not implementation proof claims.
The critical-stream lifecycle rules live in the engine module
`Http3EngineSpec.QpackStreams`, under the same `Qpack` namespace.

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
| 3.2.3 | Maximum zero forbids insertions and all encoder instructions. | `EncoderMaySend`, `applyEncoderInstr` |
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

/-- Sections 6 and 7.4; RFC 9114 Section 8: an implementation reports a
concrete stream or connection error, with the required code. HTTP/3 permits
escalating a stream error to a connection error. -/
def QpackError.allows (spec e : QpackError) : Prop :=
  e.code = spec.code ∧ e.scope ≠ .either ∧
    (spec.scope = .either ∨ e.scope = spec.scope ∨
      (spec.scope = .stream ∧ e.scope = .connection))

/-- Section 5: SETTINGS_QPACK_MAX_TABLE_CAPACITY. -/
def settingsQpackMaxTableCapacity : Nat := 0x01
/-- Section 5: SETTINGS_QPACK_BLOCKED_STREAMS. -/
def settingsQpackBlockedStreams : Nat := 0x07
/-- Section 5: the default value of both settings is zero. -/
def settingDefault : Nat := 0

/-- Section 4.2: unidirectional stream types. -/
def encoderStreamType : Nat := 0x02
def decoderStreamType : Nat := 0x03

/-! ## Static table (Section 3.1, Appendix A) -/

/-- A table entry: a field name and a field value, both octet strings. -/
structure Entry where
  name : Bytes
  value : Bytes
  deriving DecidableEq, Repr

/-- Section 3.2.1: the size of an entry is the length of its name plus the
length of its value plus 32, without Huffman encoding. -/
def Entry.size (e : Entry) : Nat := e.name.length + e.value.length + 32

private def se (n v : String) : Entry := ⟨ascii n, ascii v⟩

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

/-- Section 3.1: a static index is valid exactly when it names an entry. -/
def staticEntry (i : Nat) : Option Entry := staticTable[i]?

/-! ## Huffman code (RFC 7541 Section 5.2 and Appendix B)

RFC 9204 Section 4.1.2 uses the HPACK Huffman code unchanged. The code table,
the bits of each code, the packing into octets, the encoder and the
acceptance relation are the Huffman spec's (`Fictionet.Spec.Huffman`); the
names below are QPACK's handles on them. QPACK keeps its own reference
decoder (`huffmanDecode`, whose work `QpackWork` charges) and proves that it
decides the shared relation (`huffmanDecode_iff`). -/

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

/-- One step of reading codes: the octet whose code starts `bits`. -/
def matchSymbol (bits : List Bool) : Option (UInt8 × List Bool) :=
  (List.range 256).findSome? fun s =>
    match huffmanCode[s]? with
    | some (c, l) =>
      let cb := codeBits c l
      if cb.isPrefixOf bits then some (s.toUInt8, bits.drop l) else none
    | none => none

/-- Reads codes from the front of `bits` for as long as one matches. -/
def readSymbols : Nat → List Bool → Bytes
  | 0, _ => []
  | f + 1, bits =>
    match matchSymbol bits with
    | some (b, rest) => b :: readSymbols f rest
    | none => []

/-- Huffman decoding. The candidate is read code by code; it is accepted only
if its encoding is exactly `d`, so `huffmanDecode d = some s` implies
`huffmanEncode s = d` (see `huffmanDecode_sound`). -/
def huffmanDecode (d : Bytes) : Option Bytes :=
  let bits := bytesBits d
  let s := readSymbols bits.length bits
  if huffmanEncode s = d then some s else none

theorem huffmanDecode_sound (d s : Bytes) (h : huffmanDecode d = some s) :
    huffmanEncode s = d := by
  unfold huffmanDecode at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    exact hc
  · cases h

/-! ### The reference decoder decides the shared relation

`huffmanDecode` reads codes greedily and accepts the candidate only if the
shared encoder writes exactly the data back. Because the code is prefix-free
and no octet's code is a prefix of valid padding, the greedy reading finds
the decoded string whenever there is one, so the decoder accepts exactly the
data the Huffman spec's relation allows (RFC 7541 Section 5.2). -/

section Decoder

open Fictionet.Spec.Huffman (Sym code codeTable symBits octetSym eos prefix_free huffBits
  symsBits ValidPadding length_bitsOf code_length_ge huffmanDecodesTo_iff_encodeHuffman)

/-- What `matchSymbol` tries for one symbol number. -/
private def tryCode (bits : List Bool) (s : Nat) : Option (UInt8 × List Bool) :=
  match huffmanCode[s]? with
  | some (c, l) =>
    let cb := codeBits c l
    if cb.isPrefixOf bits then some (s.toUInt8, bits.drop l) else none
  | none => none

private theorem matchSymbol_tryCode (bits : List Bool) :
    matchSymbol bits = (List.range 256).findSome? (tryCode bits) := rfl

private theorem codeTable_get (s : Nat) (h : s < 256) :
    huffmanCode[s]? = some ((code ⟨s, by omega⟩).1, (code ⟨s, by omega⟩).2) := by
  have hl : s < codeTable.length := by
    rw [Fictionet.Spec.Huffman.codeTable_length]
    omega
  simp only [huffmanCode, code, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl,
    Option.getD_some]

private theorem tryCode_lt (bits : List Bool) (s : Nat) (h : s < 256) :
    tryCode bits s =
      if (symBits ⟨s, by omega⟩).isPrefixOf bits then
        some (s.toUInt8, bits.drop (symBits ⟨s, by omega⟩).length)
      else none := by
  unfold tryCode
  rw [codeTable_get s h, symBits, length_bitsOf]

private theorem octetSym_toUInt8 (s : Nat) (h : s < 256) :
    octetSym s.toUInt8 = ⟨s, by omega⟩ := by
  apply Fin.ext
  simp only [octetSym]
  exact UInt8.toNat_ofNat_of_lt' h

private theorem octetSym_injective {a b : UInt8} (h : octetSym a = octetSym b) : a = b := by
  have := congrArg Fin.val h
  exact UInt8.toNat_inj.mp this

/-- What `matchSymbol` reports is one octet's code and the bits after it. -/
private theorem matchSymbol_some {bits rest : List Bool} {b : UInt8}
    (h : matchSymbol bits = some (b, rest)) : symbolBits b ++ rest = bits := by
  rw [matchSymbol_tryCode] at h
  obtain ⟨s, hs, hf⟩ := List.exists_of_findSome?_eq_some h
  have hs' := List.mem_range.mp hs
  rw [tryCode_lt bits s hs'] at hf
  split at hf
  · rename_i hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    have hpre := List.prefix_iff_eq_append.mp (List.isPrefixOf_iff_prefix.mp hp)
    simp only [symbolBits, octetSym_toUInt8 s hs']
    exact hpre
  · cases hf

/-- `matchSymbol` reports nothing exactly when no octet's code starts the
bits. -/
private theorem matchSymbol_none (bits : List Bool) :
    matchSymbol bits = none ↔ ∀ b : UInt8, ¬ symbolBits b <+: bits := by
  rw [matchSymbol_tryCode, List.findSome?_eq_none_iff]
  constructor
  · intro h b hb
    have hf := h b.toNat (List.mem_range.mpr b.toNat_lt)
    rw [tryCode_lt bits b.toNat b.toNat_lt] at hf
    have hp : (symBits ⟨b.toNat, by have := b.toNat_lt; omega⟩).isPrefixOf bits = true :=
      List.isPrefixOf_iff_prefix.mpr hb
    rw [ite_eq_left hp] at hf
    cases hf
  · intro h s hs
    have hs' := List.mem_range.mp hs
    rw [tryCode_lt bits s hs']
    apply ite_eq_right
    intro hp
    apply h s.toUInt8
    simp only [symbolBits, octetSym_toUInt8 s hs']
    exact List.isPrefixOf_iff_prefix.mp hp

/-- An octet's code followed by any bits reads as that octet. -/
theorem matchSymbol_code (b : UInt8) (rest : List Bool) :
    matchSymbol (symbolBits b ++ rest) = some (b, rest) := by
  cases h : matchSymbol (symbolBits b ++ rest) with
  | none => exact absurd (List.prefix_append _ _) ((matchSymbol_none _).mp h b)
  | some found =>
    obtain ⟨b', rest'⟩ := found
    have he := matchSymbol_some h
    have hsym : octetSym b' = octetSym b := by
      rcases List.prefix_or_prefix_of_prefix (List.prefix_append (symbolBits b') rest')
          (he ▸ List.prefix_append (symbolBits b) rest) with hp | hp
      · exact prefix_free _ _ hp
      · exact (prefix_free _ _ hp).symm
    have hb := octetSym_injective hsym
    subst hb
    rw [List.append_cancel_left he]

/-- Valid padding starts with no octet's code. -/
theorem matchSymbol_padding {p : List Bool} (hp : ValidPadding p) : matchSymbol p = none := by
  rw [matchSymbol_none]
  intro b hb
  have he := prefix_free _ _ (hb.trans hp.2)
  have := congrArg Fin.val he
  have hb' := b.toNat_lt
  simp only [octetSym, eos] at this
  omega

private theorem huffBits_cons (b : UInt8) (t : Bytes) :
    huffBits (b :: t) = symbolBits b ++ huffBits t := by
  simp [huffBits, symsBits, symbolBits]

private theorem length_le_huffBits : ∀ s : Bytes, s.length ≤ (huffBits s).length
  | [] => by simp [huffBits, symsBits]
  | b :: t => by
    rw [huffBits_cons, List.length_append, List.length_cons]
    have := length_le_huffBits t
    have hc := code_length_ge (octetSym b)
    simp only [symbolBits, symBits, length_bitsOf]
    omega

/-- The codes of an octet string followed by valid padding read back as the
string. -/
theorem readSymbols_huffBits : ∀ (s : Bytes) (p : List Bool) (fuel : Nat), ValidPadding p →
    s.length ≤ fuel → readSymbols fuel (huffBits s ++ p) = s
  | [], _, 0, _, _ => rfl
  | [], p, _ + 1, hp, _ => by
    simp only [huffBits, symsBits, List.map_nil, List.flatMap_nil, List.nil_append, readSymbols,
      matchSymbol_padding hp]
  | _ :: _, _, 0, _, h => absurd h (by simp)
  | b :: t, p, fuel + 1, hp, h => by
    rw [huffBits_cons, List.append_assoc]
    simp only [readSymbols, matchSymbol_code]
    rw [readSymbols_huffBits t p fuel hp (by simp only [List.length_cons] at h; omega)]

/-- RFC 7541 Section 5.2: the reference decoder accepts exactly the data the
shared relation allows, and returns its decoded octets. -/
theorem huffmanDecode_iff (d s : Bytes) : huffmanDecode d = some s ↔ HuffmanDecodes d s := by
  constructor
  · intro h
    exact (huffmanDecodesTo_iff_encodeHuffman d s).mpr (huffmanDecode_sound d s h)
  · intro h
    have henc : huffmanEncode s = d := (huffmanDecodesTo_iff_encodeHuffman d s).mp h
    obtain ⟨p, hbits, hp⟩ := h
    have hb : bytesBits d = huffBits s ++ p := hbits
    have fuel : s.length ≤ (huffBits s ++ p).length := by
      rw [List.length_append]
      have := length_le_huffBits s
      omega
    unfold huffmanDecode
    dsimp only
    rw [hb, readSymbols_huffBits s p _ hp fuel, ite_eq_left henc]

end Decoder

/-! ## Prefixed integers (Section 4.1.1, RFC 7541 Section 5.1)

The representation is the prefix-int spec's. QPACK writes each instruction's
pattern as a byte mask already in place above the prefix (`hi`, for example
`0xC0`), where the prefix-int encoder takes the flag bits as a number to
shift; `intEncode_rfcEncode` is that conversion. QPACK's per-use limits and
their 62-bit floor are stated below. -/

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

/-- Implementation limits (Section 7.4, RFC 7541 Section 5.1). A decoder
picks them; an integer or string past them is a decoding error. The floors
are what Section 4.1.1 requires: "QPACK implementations MUST be able to
decode integers up to and including 62 bits long", so every value below 2^62
is accepted, and so is its shortest encoding, which takes at most nine
continuation octets for every prefix size QPACK uses (2^62 - 1 minus at most
255 still needs 56 or more bits, and 63 bits fill nine octets). Section 7.4
puts no floor on string length (its "large enough" is a SHOULD). -/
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

/-- RFC 7541 Section 5.1: an integer with an `n`-bit prefix in the low bits of
`b0`, continuation octets taken from `rest`. -/
def readInt (lim : Limits) (u : IntUse) (n : Nat) (b0 : UInt8) (rest : Bytes) :
    Except Fail (Nat × Bytes) :=
  let p := b0.toNat % 2 ^ n
  if p < 2 ^ n - 1 then .ok (p, rest) else readIntCont lim u (2 ^ n - 1) 0 0 rest

/-! ## String literals (Section 4.1.2, RFC 7541 Section 5.2) -/

/-- Section 4.1.2: an `N`-bit prefix string literal (2 ≤ N ≤ 8). In the first
octet, the bit worth `2^(N-1)` is the Huffman flag H and the low `N-1` bits
start the length; `hi` holds the bits above. The length counts the octets
that follow, after Huffman encoding when H is set. An encoder chooses H. -/
def strEncode (N hi : Nat) (huff : Bool) (s : Bytes) : Bytes :=
  let data := if huff then huffmanEncode s else s
  intEncode (N - 1) (hi + (if huff then 2 ^ (N - 1) else 0)) data.length ++ data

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

/-- An 8-bit prefix string literal (Section 4.1.2: "A string literal without
a prefix length noted is an 8-bit prefix string literal"). -/
def readStr8 (lim : Limits) : Bytes → Except Fail (Bytes × Bytes)
  | [] => .error .truncated
  | b :: bs => readStr lim 8 b bs

/-! ## Dynamic table (Section 3.2) -/

/-! ## Encoder instructions (Section 4.3) -/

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

inductive DecoderInstr where
  /-- Section 4.4.1, `1` + stream ID (7+). -/
  | sectionAck (streamId : Nat)
  /-- Section 4.4.2, `01` + stream ID (6+). -/
  | streamCancel (streamId : Nat)
  /-- Section 4.4.3, `00` + increment (6+). -/
  | insertCountIncrement (increment : Nat)
  deriving DecidableEq, Repr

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

/-- A field line: name, value, and whether it was (or must be) carried as a
literal with the N bit set (Sections 4.5.4, 7.1.3). -/
structure FieldLine where
  name : Bytes
  value : Bytes
  neverIndex : Bool := false
  deriving DecidableEq, Repr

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

private def bit (b : Bool) (w : Nat) : Nat := if b then w else 0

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

/-- Section 4.5.1.1: MaxEntries = floor(MaxTableCapacity / 32), where
MaxTableCapacity is the decoder's maximum (Section 3.2.3). -/
def maxEntries (maxTableCapacity : Nat) : Nat := maxTableCapacity / 32

/-- Section 4.5.1.1, encoder: EncInsertCount = 0 if ReqInsertCount = 0, else
(ReqInsertCount mod (2 * MaxEntries)) + 1. -/
def encodeRequiredInsertCount (maxTableCapacity ric : Nat) : Nat :=
  if ric = 0 then 0 else ric % (2 * maxEntries maxTableCapacity) + 1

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

/-- Section 4.5.1.2, decoder: Sign 0 gives Base = RIC + DeltaBase; Sign 1 gives
Base = RIC - DeltaBase - 1, and is invalid when RIC ≤ DeltaBase (Base MUST
NOT be negative). -/
def decodeBase (ric : Nat) (sign : Bool) (delta : Nat) : Option Nat :=
  if sign then (if ric ≤ delta then none else some (ric - delta - 1)) else some (ric + delta)

/-- Section 4.5.1, encoder: Required Insert Count (8+), then Sign and Delta
Base (7+). Sign is 0 exactly when Base ≥ RIC. -/
def encodePrefix (maxTableCapacity ric base : Nat) : Bytes :=
  intEncode 8 0 (encodeRequiredInsertCount maxTableCapacity ric) ++
    (if ric ≤ base then intEncode 7 0x00 (base - ric) else intEncode 7 0x80 (ric - base - 1))

/-- Sections 4.1 and 4.3: all complete wire encodings of one instruction.
Existence of finite sufficient limits removes implementation resource
policy, not syntax: every byte must parse to exactly this instruction.
In particular, RFC 7541 Section 5.1 permits extra zero continuation groups. -/
def EncoderInstrOctets (i : EncoderInstr) (bytes : Bytes) : Prop :=
  ∃ lim, parseEncoderInstr lim bytes = .ok (i, [])

/-- Sections 4.1 and 4.4: all complete wire encodings of decoder feedback. -/
def DecoderInstrOctets (i : DecoderInstr) (bytes : Bytes) : Prop :=
  ∃ lim, parseDecoderInstr lim bytes = .ok (i, [])

/-- Sections 4.2 and 4.3: an unframed, ordered sequence of instructions,
including every permitted integer and Huffman choice. -/
inductive EncoderStreamOctets : List EncoderInstr → Bytes → Prop where
  | nil : EncoderStreamOctets [] []
  | cons : EncoderInstrOctets i bytes → EncoderStreamOctets is rest →
      EncoderStreamOctets (i :: is) (bytes ++ rest)

/-- Section 2.1.2: the Required Insert Count of a section is one more than
the largest absolute index it references, or zero with no dynamic
references. -/
def requiredInsertCount (refs : List Nat) : Nat := refs.foldl (fun m a => max m (a + 1)) 0

/-- Sections 4.1 and 4.5.2 through 4.5.6: exactly one representation, with
either Huffman choice and any permitted prefixed integer encoding. -/
def RepOctets (rep : Rep) (bytes : Bytes) : Prop :=
  ∃ lim, parseRep lim bytes = .ok (rep, [])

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

/-! ## Interface: the codec as the HTTP/3 engine uses it

Below the codec are the octets of QUIC streams: the peer's encoder and
decoder streams after their stream type (Section 4.2), and encoded field
sections, which are HEADERS payloads and PUSH_PROMISE payloads after the
Push ID (RFC 9114 Sections 7.2.2 and 7.2.5). Above it is the HTTP/3 engine
(`Http3EngineSpec`), which holds both dynamic tables and every rule that
spans more than one instruction or section.

A codec has a whole-input mathematical view (`Codec`). Its reads are stateless: an instruction
read returns one instruction and the octets after it, and a section read
returns the raw prefix fields (`Prefix`) and the representations in order.
Required Insert Count reconstruction and Base (Section 4.5.1) need the
decoder's maximum capacity and insert count, so the engine does them. An
instruction read that is `truncated` means the octets end inside the
instruction and more must arrive. This does not require a runtime to retain
and repeatedly parse that prefix. `Streaming.Reader` below has explicit
resumable state and proves the same meanings. The writes return octets the
matching `Octets` relation allows; `Streaming.Writer` exposes their successive
pieces under output backpressure. `CodecObligations` specifies the whole-input
view. The streaming obligations specify the incremental calls. -/

namespace Interface

/-- The fields of an encoded field section prefix as read from the wire
(Section 4.5.1): the encoded Required Insert Count, the Sign bit and Delta
Base. -/
structure Prefix where
  encodedRequired : Nat
  sign : Bool
  delta : Nat
  deriving DecidableEq, Repr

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

/-- Section 4.5: an ordered sequence of representations, each with any
permitted encoding. -/
inductive RepsOctets : List Rep → Bytes → Prop where
  | nil : RepsOctets [] []
  | cons : RepOctets r bytes → RepsOctets rs rest → RepsOctets (r :: rs) (bytes ++ rest)

/-- Section 4.5: an encoded field section for the decoder's maximum table
capacity, Required Insert Count `ric` and Base `base`: the prefix, then the
representations in order. -/
def SectionOctets (maxTableCapacity ric base : Nat) (reps : List Rep) (bytes : Bytes) : Prop :=
  ∃ p rs, PrefixOctets maxTableCapacity ric base p ∧ RepsOctets reps rs ∧ bytes = p ++ rs

/-- A codec's whole-input mathematical view. Its list results are not a
runtime requirement to materialize a complete field section. -/
structure Codec where
  /-- Read one encoder instruction from the front of the octets. -/
  readEncoder : Limits → Bytes → Except Fail (EncoderInstr × Bytes)
  /-- Read one decoder instruction from the front of the octets. -/
  readDecoder : Limits → Bytes → Except Fail (DecoderInstr × Bytes)
  /-- Read one complete encoded field section. -/
  readSection : Limits → Bytes → Except Fail (Prefix × List Rep)
  /-- Write one encoder instruction. -/
  writeEncoder : EncoderInstr → Bytes
  /-- Write one decoder instruction. -/
  writeDecoder : DecoderInstr → Bytes
  /-- Write a field section for the decoder's maximum table capacity, the
  Required Insert Count, the Base and the representations. -/
  writeSection : Nat → Nat → Nat → List Rep → Bytes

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

/-! ### Obligations -/

/-- What a codec implementation proves. -/
structure CodecObligations (c : Codec) : Prop where
  /-- Encoder instructions are read as Section 4.3 states, in the stated
  detection order. -/
  readEncoder : ∀ lim b, c.readEncoder lim b = parseEncoderInstr lim b
  /-- Decoder instructions are read as Section 4.4 states. -/
  readDecoder : ∀ lim b, c.readDecoder lim b = parseDecoderInstr lim b
  /-- Field sections are read as Sections 4.5.1 to 4.5.6 state. -/
  readSection : ∀ lim b, c.readSection lim b = readSection lim b
  /-- A written encoder instruction is one encoding of it (Sections 4.1, 4.3). -/
  writeEncoder : ∀ i, EncoderInstrOctets i (c.writeEncoder i)
  /-- A written decoder instruction is one encoding of it (Sections 4.1, 4.4). -/
  writeDecoder : ∀ i, DecoderInstrOctets i (c.writeDecoder i)
  /-- A written field section is one encoding of its prefix and
  representations (Sections 4.5.1 to 4.5.6). -/
  writeSection : ∀ maxTableCapacity ric base reps,
    SectionOctets maxTableCapacity ric base reps (c.writeSection maxTableCapacity ric base reps)

end Interface

/-! ## Resumable wire reading

RFC 9204 sections 4.1–4.5 describe elements of ordered byte streams, not
transport read boundaries. The whole-input functions above are mathematical
meanings. Requiring a caller to reconstruct and reparse the whole prefix on
every read would impose unnecessary retention and repeated work. This machine
keeps an integer accumulator or the current string, and visits each input byte
once. Huffman validation happens once, when that string is complete. Dynamic
table lookup, blocked sections and stream cancellation remain engine duties.
-/

namespace Streaming

inductive Mode where
  | encoder | decoder | prefix | representation
  deriving DecidableEq, Repr

inductive Output where
  | encoder (value : EncoderInstr)
  | decoder (value : DecoderInstr)
  | prefix (value : Interface.Prefix)
  | representation (value : Rep)
  deriving DecidableEq, Repr

inductive Reference where
  | static | relative | postBase
  deriving DecidableEq, Repr

def Reference.at : Reference → Nat → FieldRef
  | .static, n => .static n
  | .relative, n => .relative n
  | .postBase, n => .postBase n

inductive StringNext where
  | encoderName
  | encoderValue (name : Bytes)
  | encoderReference (name : InsRef)
  | representationName (never : Bool)
  | representationValue (never : Bool) (name : Bytes)
  | representationReference (never : Bool) (name : FieldRef)
  deriving DecidableEq, Repr

inductive NumberNext where
  | capacity | duplicate | acknowledgement | cancellation | increment | required
  | encoderReference (isStatic : Bool)
  | delta (required : Nat) (sign : Bool)
  | indexed (kind : Reference)
  | literalReference (never : Bool) (kind : Reference)
  | length (huffman : Bool) (next : StringNext)
  deriving DecidableEq, Repr

/-- Flat resumable state. `reversed` contains only the current string.
The name retained by a value continuation is the other string of this element.
There is no list of preceding instructions or representations. -/
inductive State where
  | head (mode : Mode)
  | integer (use : IntUse) (value shift count : Nat) (next : NumberNext)
  | stringHead (next : StringNext)
  | stringData (huffman : Bool) (remainingAfterNext : Nat) (reversed : Bytes) (next : StringNext)
  | deltaHead (required : Nat)
  | done (value : Output)
  | failed (error : Fail)
  deriving DecidableEq, Repr

def stringDone : StringNext → Bytes → State
  | .encoderName, name => .stringHead (.encoderValue name)
  | .encoderValue name, value => .done (.encoder (.insertLiteral name value))
  | .encoderReference name, value => .done (.encoder (.insertNameRef name value))
  | .representationName never, name => .stringHead (.representationValue never name)
  | .representationValue never name, value => .done (.representation (.literal never name value))
  | .representationReference never name, value =>
      .done (.representation (.literalRef never name value))

def payloadDone (huffman : Bool) (next : StringNext) (bytes : Bytes) : State :=
  if huffman then
    match huffmanDecode bytes with
    | none => .failed .badHuffman
    | some decoded => stringDone next decoded
  else stringDone next bytes

def numberDone (lim : Limits) : NumberNext → Nat → State
  | .capacity, n => .done (.encoder (.setCapacity n))
  | .duplicate, n => .done (.encoder (.duplicate n))
  | .acknowledgement, n => .done (.decoder (.sectionAck n))
  | .cancellation, n => .done (.decoder (.streamCancel n))
  | .increment, n => .done (.decoder (.insertCountIncrement n))
  | .required, n => .deltaHead n
  | .encoderReference isStatic, n =>
      .stringHead (.encoderReference (if isStatic then .static n else .dynamic n))
  | .delta required sign, n => .done (.prefix ⟨required, sign, n⟩)
  | .indexed kind, n => .done (.representation (.indexed (kind.at n)))
  | .literalReference never kind, n => .stringHead (.representationReference never (kind.at n))
  | .length huffman next, n =>
      if n > lim.maxStringLength then .failed .overLimit
      else if n = 0 then payloadDone huffman next []
      else .stringData huffman (n - 1) [] next

def numberStart (lim : Limits) (use : IntUse) (width : Nat) (next : NumberNext)
    (byte : UInt8) : State :=
  let value := byte.toNat % 2 ^ width
  if value < 2 ^ width - 1 then numberDone lim next value
  else .integer use (2 ^ width - 1) 0 0 next

def stringStart (lim : Limits) (width : Nat) (next : StringNext) (byte : UInt8) : State :=
  numberStart lim .stringLength (width - 1)
    (.length ((byte.toNat / 2 ^ (width - 1)) % 2 == 1) next) byte

/-- One byte is consumed only in a nonterminal state. The continuation
count and value checks are exactly `readIntCont`, including permitted zero
extension and the RFC's 62-bit minimum. A production accumulator uses checked
arithmetic against the configured limit before addition or shifting. -/
def stepByte (lim : Limits) (state : State) (byte : UInt8) : State :=
  let x := byte.toNat
  match state with
  | .done _ | .failed _ => state
  | .integer use value shift count next =>
      let count := count + 1
      let value := value + (x % 128) * 2 ^ shift
      if count > lim.maxOctets use ∨ value > lim.maxValue use then .failed .overLimit
      else if x ≥ 128 then .integer use value (shift + 7) count next
      else numberDone lim next value
  | .stringHead next => stringStart lim 8 next byte
  | .stringData huffman remaining reversed next =>
      if remaining = 0 then payloadDone huffman next (byte :: reversed).reverse
      else .stringData huffman (remaining - 1) (byte :: reversed) next
  | .deltaHead required => numberStart lim .deltaBase 7 (.delta required (x ≥ 128)) byte
  | .head .prefix => numberStart lim .requiredInsertCount 8 .required byte
  | .head .encoder =>
      if x ≥ 0x80 then numberStart lim .nameIndex 6 (.encoderReference ((x / 0x40) % 2 == 1)) byte
      else if x ≥ 0x40 then stringStart lim 6 .encoderName byte
      else if x ≥ 0x20 then numberStart lim .capacity 5 .capacity byte
      else numberStart lim .duplicateIndex 5 .duplicate byte
  | .head .decoder =>
      if x ≥ 0x80 then numberStart lim .streamId 7 .acknowledgement byte
      else if x ≥ 0x40 then numberStart lim .streamId 6 .cancellation byte
      else numberStart lim .increment 6 .increment byte
  | .head .representation =>
      if x ≥ 0x80 then
        numberStart lim .fieldIndex 6 (.indexed (if (x / 0x40) % 2 == 1 then .static else .relative)) byte
      else if x ≥ 0x40 then
        numberStart lim .fieldIndex 4
          (.literalReference ((x / 0x20) % 2 == 1) (if (x / 0x10) % 2 == 1 then .static else .relative)) byte
      else if x ≥ 0x20 then stringStart lim 4 (.representationName ((x / 0x10) % 2 == 1)) byte
      else if x ≥ 0x10 then numberStart lim .fieldIndex 4 (.indexed .postBase) byte
      else numberStart lim .fieldIndex 3 (.literalReference ((x / 0x08) % 2 == 1) .postBase) byte

def terminal : State → Bool
  | .done _ | .failed _ => true
  | _ => false

/-- Consume only the prefix belonging to the current element. A completed
element occupies the result slot until its caller takes it. The unconsumed
suffix stays with the source. Empty input is not an end-of-section signal. -/
def feed (lim : Limits) (state : State) : Bytes → State × Bytes
  | [] => (state, [])
  | byte :: rest =>
      if terminal state then (state, byte :: rest)
      else feed lim (stepByte lim state byte) rest

def finish : State → Except Fail Output
  | .done value => .ok value
  | .failed error => .error error
  | _ => .error .truncated

def mapResult (make : α → Output) : Except Fail (α × Bytes) → Except Fail (Output × Bytes)
  | .error error => .error error
  | .ok (value, rest) => .ok (make value, rest)

/-- The batch meaning of a completed string and its remaining continuation. -/
def afterString (lim : Limits) (next : StringNext) (value rest : Bytes) : Except Fail (Output × Bytes) :=
  match next with
  | .encoderName => mapResult (fun v => .encoder (.insertLiteral value v)) (readStr8 lim rest)
  | .encoderValue name => .ok (.encoder (.insertLiteral name value), rest)
  | .encoderReference name => .ok (.encoder (.insertNameRef name value), rest)
  | .representationName never =>
      mapResult (fun v => .representation (.literal never value v)) (readStr8 lim rest)
  | .representationValue never name => .ok (.representation (.literal never name value), rest)
  | .representationReference never name => .ok (.representation (.literalRef never name value), rest)

def afterPayload (lim : Limits) (huffman : Bool) (next : StringNext) (value rest : Bytes) :
    Except Fail (Output × Bytes) :=
  if huffman then
    match huffmanDecode value with
    | none => .error .badHuffman
    | some decoded => afterString lim next decoded rest
  else afterString lim next value rest

def afterNumber (lim : Limits) (next : NumberNext) (n : Nat) (rest : Bytes) : Except Fail (Output × Bytes) :=
  match next with
  | .capacity => .ok (.encoder (.setCapacity n), rest)
  | .duplicate => .ok (.encoder (.duplicate n), rest)
  | .acknowledgement => .ok (.decoder (.sectionAck n), rest)
  | .cancellation => .ok (.decoder (.streamCancel n), rest)
  | .increment => .ok (.decoder (.insertCountIncrement n), rest)
  | .required =>
      match rest with
      | [] => .error .truncated
      | b :: bs => mapResult (fun delta => .prefix ⟨n, b.toNat ≥ 128, delta⟩) (readInt lim .deltaBase 7 b bs)
  | .encoderReference isStatic =>
      mapResult (fun value => .encoder (.insertNameRef (if isStatic then .static n else .dynamic n) value))
        (readStr8 lim rest)
  | .delta required sign => .ok (.prefix ⟨required, sign, n⟩, rest)
  | .indexed kind => .ok (.representation (.indexed (kind.at n)), rest)
  | .literalReference never kind =>
      mapResult (fun value => .representation (.literalRef never (kind.at n) value)) (readStr8 lim rest)
  | .length huffman next =>
      if n > lim.maxStringLength then .error .overLimit
      else if rest.length < n then .error .truncated
      else afterPayload lim huffman next (rest.take n) (rest.drop n)

def bindNumber (lim : Limits) (next : NumberNext) : Except Fail (Nat × Bytes) → Except Fail (Output × Bytes)
  | .error error => .error error
  | .ok (value, rest) => afterNumber lim next value rest

def bindString (lim : Limits) (next : StringNext) : Except Fail (Bytes × Bytes) → Except Fail (Output × Bytes)
  | .error error => .error error
  | .ok (value, rest) => afterString lim next value rest

/-- A residual has a batch meaning for every possible future suffix.
The partial integer is summarized by three numbers. Only a current string's
already accepted octets occur in this meaning; earlier elements are absent. -/
def resume (lim : Limits) (state : State) (rest : Bytes) : Except Fail (Output × Bytes) :=
  match state with
  | .head .encoder => mapResult Output.encoder (parseEncoderInstr lim rest)
  | .head .decoder => mapResult Output.decoder (parseDecoderInstr lim rest)
  | .head .prefix => mapResult Output.prefix (Interface.readPrefix lim rest)
  | .head .representation => mapResult Output.representation (parseRep lim rest)
  | .integer use value shift count next => bindNumber lim next (readIntCont lim use value shift count rest)
  | .stringHead next => bindString lim next (readStr8 lim rest)
  | .stringData huffman remaining reversed next =>
      if rest.length < remaining + 1 then .error .truncated
      else afterPayload lim huffman next (reversed.reverse ++ rest.take (remaining + 1))
        (rest.drop (remaining + 1))
  | .deltaHead required => afterNumber lim .required required rest
  | .done value => .ok (value, rest)
  | .failed error => .error error

theorem resume_stringDone (lim : Limits) (next : StringNext) (value rest : Bytes) :
    resume lim (stringDone next value) rest = afterString lim next value rest := by
  cases next <;> simp only [stringDone, resume, bindString, afterString]
  all_goals cases readStr8 lim rest <;> rfl

theorem resume_payloadDone (lim : Limits) (huffman : Bool) (next : StringNext) (value rest : Bytes) :
    resume lim (payloadDone huffman next value) rest = afterPayload lim huffman next value rest := by
  cases huffman <;> simp only [payloadDone, afterPayload, Bool.false_eq_true, ite_false, ite_true]
  · exact resume_stringDone _ _ _ _
  · cases huffmanDecode value with
    | none => rfl
    | some decoded => exact resume_stringDone _ _ _ _

theorem resume_numberDone (lim : Limits) (next : NumberNext) (value : Nat) (rest : Bytes) :
    resume lim (numberDone lim next value) rest = afterNumber lim next value rest := by
  cases next <;> try rfl
  case encoderReference isStatic =>
    simp only [numberDone, resume, afterNumber, bindString]
    cases readStr8 lim rest <;> rfl
  case literalReference never kind =>
    simp only [numberDone, resume, afterNumber, bindString]
    cases readStr8 lim rest <;> rfl
  case length huffman next =>
    by_cases large : value > lim.maxStringLength
    · simp only [numberDone, afterNumber, large, ite_true, resume]
    · by_cases zero : value = 0
      · subst value
        simp only [numberDone, afterNumber, large, ite_false, ite_true,
          resume_payloadDone, Nat.not_lt_zero, List.take_zero, List.drop_zero]
      · have positive : value - 1 + 1 = value := by omega
        simp only [numberDone, afterNumber, large, zero, ite_false,
          resume, positive, List.reverse_nil, List.nil_append]

theorem resume_numberStart (lim : Limits) (use : IntUse) (width : Nat) (next : NumberNext)
    (byte : UInt8) (rest : Bytes) :
    resume lim (numberStart lim use width next byte) rest =
      bindNumber lim next (readInt lim use width byte rest) := by
  simp only [numberStart, readInt]
  split
  · exact resume_numberDone _ _ _ _
  · rfl

theorem resume_stringStart (lim : Limits) (width : Nat) (next : StringNext)
    (byte : UInt8) (rest : Bytes) :
    resume lim (stringStart lim width next byte) rest = bindString lim next (readStr lim width byte rest) := by
  simp only [stringStart, resume_numberStart]
  unfold readStr
  cases readInt lim IntUse.stringLength (width - 1) byte rest with
  | error error => rfl
  | ok pair =>
    rcases pair with ⟨n, rest⟩
    simp only [bindNumber, afterNumber]
    split
    · rfl
    · split
      · rfl
      · unfold afterPayload
        split
        · cases huffmanDecode (List.take n rest) <;> rfl
        · rfl

/-- Advancing the resumable state preserves the exact batch meaning.
This connects incremental parsing to the existing RFC definitions. -/
theorem stepByte_meaning (lim : Limits) (state : State) (byte : UInt8) (rest : Bytes)
    (active : terminal state = false) :
    resume lim state (byte :: rest) = resume lim (stepByte lim state byte) rest := by
  cases state with
  | done value => cases active
  | failed error => cases active
  | integer use value shift count next =>
      simp only [resume, readIntCont_cons, stepByte]
      split
      · rfl
      · split
        · rfl
        · exact (resume_numberDone _ _ _ _).symm
  | stringHead next => exact (resume_stringStart _ _ _ _ _).symm
  | deltaHead required =>
      simp only [stepByte, resume_numberStart]
      simp only [resume, afterNumber]
      cases readInt lim IntUse.deltaBase 7 byte rest <;> rfl
  | stringData huffman remaining reversed next =>
      cases remaining with
      | zero =>
          simp only [stepByte, ite_true, resume_payloadDone]
          simp [resume]
      | succ n =>
          simp only [resume, stepByte, Nat.succ_ne_zero,
            ite_false, Nat.add_sub_cancel, List.length_cons, Nat.add_lt_add_iff_right,
            List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc,
            List.singleton_append]
  | head mode =>
      cases mode <;> simp only [stepByte]
      all_goals repeat' first | rw [resume_numberStart] | rw [resume_stringStart] | split
      all_goals simp only [resume, parseEncoderInstr, parseDecoderInstr, parseRep,
        Interface.readPrefix]
      all_goals try simp_all only [ite_true, ite_false]
      all_goals repeat' first | rfl | split
      all_goals simp_all [mapResult, bindNumber, bindString, afterNumber, afterString, Reference.at]

/-- Chunking carries the exact unconsumed suffix into the next call. This
holds for every byte string, including malformed and over-limit input. -/
theorem feed_append (lim : Limits) (state : State) (first second : Bytes) :
    feed lim state (first ++ second) =
      let result := feed lim state first
      feed lim result.1 (result.2 ++ second) := by
  induction first generalizing state with
  | nil => rfl
  | cons byte rest ih =>
      simp only [List.cons_append, feed]
      split
      · rename_i h
        simp [feed, h]
      · exact ih _

/-- Every suffix has the same meaning after any accepted chunk. This is
stronger than equality only when an element happens to finish at a cut. -/
theorem feed_meaning (lim : Limits) (state : State) (chunk future : Bytes) :
    resume lim state (chunk ++ future) =
      let result := feed lim state chunk
      resume lim result.1 (result.2 ++ future) := by
  induction chunk generalizing state with
  | nil => rfl
  | cons byte rest ih =>
      simp only [List.cons_append, feed]
      split
      · rfl
      · rename_i active
        rw [stepByte_meaning lim state byte (rest ++ future) (Bool.eq_false_iff.mpr active)]
        exact ih _

def observe (state : State) (rest : Bytes) : Except Fail (Output × Bytes) :=
  match finish state with
  | .ok value => .ok (value, rest)
  | .error error => .error error

theorem resume_empty (lim : Limits) (state : State) : resume lim state [] = observe state [] := by
  cases state with
  | head mode => cases mode <;> rfl
  | integer use value shift count next => rfl
  | stringHead next => rfl
  | stringData huffman remaining reversed next => simp [resume, observe, finish]
  | deltaHead required => rfl
  | done value => rfl
  | failed error => rfl

theorem feed_observe (lim : Limits) (state : State) (bytes : Bytes) :
    resume lim state bytes =
      let result := feed lim state bytes
      observe result.1 result.2 := by
  induction bytes generalizing state with
  | nil => exact resume_empty _ _
  | cons byte rest ih =>
      simp only [feed]
      split
      · rename_i stopped
        cases state <;> try cases stopped
        all_goals rfl
      · rename_i active
        rw [stepByte_meaning lim state byte rest (Bool.eq_false_iff.mpr active)]
        exact ih _

/-- A batch call may be derived from the incremental reader. These equations
retain all syntax, detection order, limits, and unconsumed suffix behavior of
the original codecs. They are not assumptions on the implementation. -/
def read (lim : Limits) (mode : Mode) (bytes : Bytes) : Except Fail (Output × Bytes) :=
  let result := feed lim (.head mode) bytes
  observe result.1 result.2

theorem read_encoder (lim : Limits) (bytes : Bytes) :
    read lim .encoder bytes = mapResult Output.encoder (parseEncoderInstr lim bytes) :=
  (feed_observe lim (.head .encoder) bytes).symm

theorem read_decoder (lim : Limits) (bytes : Bytes) :
    read lim .decoder bytes = mapResult Output.decoder (parseDecoderInstr lim bytes) :=
  (feed_observe lim (.head .decoder) bytes).symm

theorem read_prefix (lim : Limits) (bytes : Bytes) :
    read lim .prefix bytes = mapResult Output.prefix (Interface.readPrefix lim bytes) :=
  (feed_observe lim (.head .prefix) bytes).symm

theorem read_representation (lim : Limits) (bytes : Bytes) :
    read lim .representation bytes = mapResult Output.representation (parseRep lim bytes) :=
  (feed_observe lim (.head .representation) bytes).symm

private theorem symbols_length (fuel : Nat) (bits : List Bool) :
    (readSymbols fuel bits).length ≤ fuel := by
  induction fuel generalizing bits with
  | zero => simp [readSymbols]
  | succ fuel ih =>
      simp only [readSymbols]
      split
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih _)
      · simp

theorem huffman_length {encoded decoded : Bytes} (decodedAs : huffmanDecode encoded = some decoded) :
    decoded.length ≤ 8 * encoded.length := by
  unfold huffmanDecode at decodedAs
  simp only at decodedAs
  split at decodedAs
  · cases decodedAs
    have bound := symbols_length (bytesBits encoded).length (bytesBits encoded)
    have length : (bytesBits encoded).length = 8 * encoded.length := by
      exact Fictionet.Spec.Huffman.length_octetsBits encoded
    simpa [length] using bound
  · cases decodedAs

def StringNext.Safe (limit : Nat) : StringNext → Prop
  | .encoderValue name | .representationValue _ name => name.length ≤ limit
  | _ => True

def NumberNext.Safe (limit : Nat) : NumberNext → Prop
  | .length _ next => next.Safe limit
  | _ => True

def Output.Safe (limit : Nat) : Output → Prop
  | .encoder (.insertLiteral name value) | .representation (.literal _ name value) =>
      name.length ≤ limit ∧ value.length ≤ limit
  | .encoder (.insertNameRef _ value) | .representation (.literalRef _ _ value) => value.length ≤ limit
  | _ => True

/-- All variable-sized retained fields are covered. The raw current string
is charged together with its remaining declared bytes before they arrive.
Decoded Huffman strings have a finite bound even though their wire length is
smaller. Eight is a conservative bound, not an additional protocol refusal. -/
def MemorySafe (lim : Limits) : State → Prop
  | .integer _ _ _ _ next => next.Safe (8 * lim.maxStringLength)
  | .stringHead next => next.Safe (8 * lim.maxStringLength)
  | .stringData _ remaining reversed next =>
      reversed.length + remaining + 1 ≤ lim.maxStringLength ∧ next.Safe (8 * lim.maxStringLength)
  | .done out => out.Safe (8 * lim.maxStringLength)
  | _ => True

theorem stringDone_memory (lim : Limits) (next : StringNext) (value : Bytes)
    (hn : next.Safe (8 * lim.maxStringLength)) (hv : value.length ≤ 8 * lim.maxStringLength) :
    MemorySafe lim (stringDone next value) := by
  cases next <;> simp_all [stringDone, MemorySafe, StringNext.Safe, Output.Safe]

theorem payloadDone_memory (lim : Limits) (huffman : Bool) (next : StringNext) (value : Bytes)
    (hn : next.Safe (8 * lim.maxStringLength)) (hv : value.length ≤ lim.maxStringLength) :
    MemorySafe lim (payloadDone huffman next value) := by
  unfold payloadDone
  split
  · split
    · trivial
    · rename_i decoded hd
      apply stringDone_memory _ _ _ hn
      have := huffman_length hd
      omega
  · apply stringDone_memory _ _ _ hn
    omega

theorem numberDone_memory (lim : Limits) (next : NumberNext) (value : Nat)
    (hn : next.Safe (8 * lim.maxStringLength)) : MemorySafe lim (numberDone lim next value) := by
  cases next <;> try trivial
  case length huffman next =>
    simp only [numberDone]
    split
    · trivial
    · split
      · exact payloadDone_memory _ _ _ _ hn (by simp)
      · simp only [MemorySafe, List.length_nil]
        exact ⟨by omega, hn⟩

theorem numberStart_memory (lim : Limits) (use : IntUse) (width : Nat) (next : NumberNext) (byte : UInt8)
    (hn : next.Safe (8 * lim.maxStringLength)) : MemorySafe lim (numberStart lim use width next byte) := by
  simp only [numberStart]
  split
  · exact numberDone_memory _ _ _ hn
  · exact hn

theorem stringStart_memory (lim : Limits) (width : Nat) (next : StringNext) (byte : UInt8)
    (hn : next.Safe (8 * lim.maxStringLength)) : MemorySafe lim (stringStart lim width next byte) :=
  numberStart_memory _ _ _ _ _ hn

theorem stepByte_memory (lim : Limits) (state : State) (byte : UInt8)
    (safe : MemorySafe lim state) : MemorySafe lim (stepByte lim state byte) := by
  cases state with
  | done value => exact safe
  | failed error => trivial
  | integer use value shift count next =>
      simp only [stepByte]
      split
      · trivial
      · split
        · exact safe
        · exact numberDone_memory _ _ _ safe
  | stringHead next => exact stringStart_memory _ _ _ _ safe
  | deltaHead required => exact numberStart_memory _ _ _ _ _ trivial
  | stringData huffman remaining reversed next =>
      simp only [stepByte]
      split
      · apply payloadDone_memory _ _ _ _ safe.2
        simp only [List.length_reverse, List.length_cons]
        have := safe.1
        omega
      · simp only [MemorySafe, List.length_cons]
        have := safe.1
        exact ⟨by omega, safe.2⟩
  | head mode =>
      cases mode <;> simp only [stepByte]
      all_goals repeat' first
        | exact numberStart_memory _ _ _ _ _ trivial
        | exact stringStart_memory _ _ _ _ trivial
        | split

theorem feed_memory (lim : Limits) (state : State) (bytes : Bytes)
    (safe : MemorySafe lim state) : MemorySafe lim (feed lim state bytes).1 := by
  induction bytes generalizing state with
  | nil => exact safe
  | cons byte rest ih =>
      simp only [feed]
      split
      · exact safe
      · exact ih _ (stepByte_memory _ _ _ safe)

/-- The accumulator cannot grow with an indefinitely continued integer.
Its value and continuation count are checked against the configured limits.
The shift is derived from that bounded count, not a separate unbounded clock. -/
def AccumulatorSafe (lim : Limits) : State → Prop
  | .integer use value shift count _ =>
      value ≤ lim.maxValue use ∧ count ≤ lim.maxOctets use ∧ shift = 7 * count
  | _ => True

private theorem stringDone_accumulator (lim : Limits) (next : StringNext) (value : Bytes) :
    AccumulatorSafe lim (stringDone next value) := by cases next <;> trivial

private theorem payloadDone_accumulator (lim : Limits) (huffman : Bool) (next : StringNext) (value : Bytes) :
    AccumulatorSafe lim (payloadDone huffman next value) := by
  unfold payloadDone
  split
  · split
    · trivial
    · exact stringDone_accumulator _ _ _
  · exact stringDone_accumulator _ _ _

private theorem numberDone_accumulator (lim : Limits) (next : NumberNext) (value : Nat) :
    AccumulatorSafe lim (numberDone lim next value) := by
  cases next <;> try trivial
  case length huffman next =>
    simp only [numberDone]
    split
    · trivial
    · split
      · exact payloadDone_accumulator _ _ _ _
      · trivial

theorem numberStart_accumulator (lim : Limits) (use : IntUse) (width : Nat) (next : NumberNext)
    (byte : UInt8) (widthBound : width ≤ 8) :
    AccumulatorSafe lim (numberStart lim use width next byte) := by
  simp only [numberStart]
  split
  · exact numberDone_accumulator _ _ _
  · refine ⟨?_, Nat.zero_le _, rfl⟩
    have power := Nat.pow_le_pow_right (by decide : 1 ≤ 2) widthBound
    have floor := lim.value_floor use
    change 2 ^ width ≤ 256 at power
    have minimum : 255 ≤ 2 ^ 62 - 1 := by decide
    omega

private theorem stringStart_accumulator (lim : Limits) (width : Nat) (next : StringNext)
    (byte : UInt8) (widthBound : width ≤ 8) :
    AccumulatorSafe lim (stringStart lim width next byte) :=
  numberStart_accumulator _ _ _ _ _ (by omega)

theorem stepByte_accumulator (lim : Limits) (state : State) (byte : UInt8)
    (safe : AccumulatorSafe lim state) : AccumulatorSafe lim (stepByte lim state byte) := by
  cases state with
  | done value => trivial
  | failed error => trivial
  | integer use value shift count next =>
      simp only [stepByte]
      split
      · trivial
      · rename_i bounded
        split
        · simp only [AccumulatorSafe]
          have shiftBound := safe.2.2
          exact ⟨by omega, by omega, by omega⟩
        · exact numberDone_accumulator _ _ _
  | stringHead next => exact stringStart_accumulator _ _ _ _ (by decide)
  | deltaHead required => exact numberStart_accumulator _ _ _ _ _ (by decide)
  | stringData huffman remaining reversed next =>
      simp only [stepByte]
      split
      · exact payloadDone_accumulator _ _ _ _
      · trivial
  | head mode =>
      cases mode <;> simp only [stepByte]
      all_goals repeat' first
        | exact numberStart_accumulator _ _ _ _ _ (by decide)
        | exact stringStart_accumulator _ _ _ _ (by decide)
        | split

theorem feed_accumulator (lim : Limits) (state : State) (bytes : Bytes)
    (safe : AccumulatorSafe lim state) : AccumulatorSafe lim (feed lim state bytes).1 := by
  induction bytes generalizing state with
  | nil => exact safe
  | cons byte rest ih =>
      simp only [feed]
      split
      · exact safe
      · exact ih _ (stepByte_accumulator _ _ _ safe)

/-- A conservative scalar bound derived only from trusted decoder limits.
It is not a new rejection threshold. Individual reads retain their original,
use-specific limits and the required 62-bit floor. -/
def scalarLimit (lim : Limits) : Nat :=
  256 + lim.maxValue .capacity + lim.maxValue .nameIndex + lim.maxValue .duplicateIndex +
    lim.maxValue .stringLength + lim.maxValue .streamId + lim.maxValue .increment +
    lim.maxValue .requiredInsertCount + lim.maxValue .deltaBase + lim.maxValue .fieldIndex

private theorem scalar_floor (lim : Limits) : 256 ≤ scalarLimit lim := by unfold scalarLimit; omega
private theorem scalar_use (lim : Limits) (use : IntUse) : lim.maxValue use ≤ scalarLimit lim := by
  cases use <;> unfold scalarLimit <;> omega

def insRefNumber (limit : Nat) : InsRef → Prop
  | .static n | .dynamic n => n ≤ limit

def fieldRefNumber (limit : Nat) : FieldRef → Prop
  | .static n | .relative n | .postBase n => n ≤ limit

def StringNext.Numbers (limit : Nat) : StringNext → Prop
  | .encoderReference ref => insRefNumber limit ref
  | .representationReference _ ref => fieldRefNumber limit ref
  | _ => True

def NumberNext.Numbers (limit : Nat) : NumberNext → Prop
  | .delta ric _ => ric ≤ limit
  | .length _ next => next.Numbers limit
  | _ => True

def Output.Numbers (limit : Nat) : Output → Prop
  | .encoder (.setCapacity n) | .encoder (.duplicate n) => n ≤ limit
  | .encoder (.insertNameRef ref _) => insRefNumber limit ref
  | .decoder (.sectionAck n) | .decoder (.streamCancel n) | .decoder (.insertCountIncrement n) => n ≤ limit
  | .prefix header => header.encodedRequired ≤ limit ∧ header.delta ≤ limit
  | .representation (.indexed ref) | .representation (.literalRef _ ref _) => fieldRefNumber limit ref
  | _ => True

/-- All stored decoded indices, prefix values and continuation operands.
String extents are covered by `MemorySafe`; shifts/counts by `AccumulatorSafe`. -/
def Numbers (lim : Limits) : State → Prop
  | .integer _ value _ _ next => value ≤ scalarLimit lim ∧ next.Numbers (scalarLimit lim)
  | .stringHead next | .stringData _ _ _ next => next.Numbers (scalarLimit lim)
  | .deltaHead required => required ≤ scalarLimit lim
  | .done out => out.Numbers (scalarLimit lim)
  | _ => True

private theorem stringDone_numbers (lim : Limits) (next : StringNext) (value : Bytes)
    (safe : next.Numbers (scalarLimit lim)) : Numbers lim (stringDone next value) := by
  cases next <;> exact safe

private theorem payloadDone_numbers (lim : Limits) (huffman : Bool) (next : StringNext) (value : Bytes)
    (safe : next.Numbers (scalarLimit lim)) : Numbers lim (payloadDone huffman next value) := by
  unfold payloadDone
  split
  · split
    · trivial
    · exact stringDone_numbers _ _ _ safe
  · exact stringDone_numbers _ _ _ safe

private theorem numberDone_numbers (lim : Limits) (next : NumberNext) (value : Nat)
    (safe : next.Numbers (scalarLimit lim)) (bounded : value ≤ scalarLimit lim) :
    Numbers lim (numberDone lim next value) := by
  cases next <;> try exact bounded
  case encoderReference isStatic => cases isStatic <;> exact bounded
  case delta required sign => exact ⟨safe, bounded⟩
  case indexed kind => cases kind <;> exact bounded
  case literalReference never kind => cases kind <;> exact bounded
  case length huffman next =>
    simp only [numberDone]
    split
    · trivial
    · split
      · exact payloadDone_numbers _ _ _ _ safe
      · exact safe

private theorem numberStart_numbers (lim : Limits) (use : IntUse) (width : Nat) (next : NumberNext)
    (byte : UInt8) (widthBound : width ≤ 8) (safe : next.Numbers (scalarLimit lim)) :
    Numbers lim (numberStart lim use width next byte) := by
  have power := Nat.pow_le_pow_right (by decide : 1 ≤ 2) widthBound
  change 2 ^ width ≤ 256 at power
  have floor := scalar_floor lim
  simp only [numberStart]
  split
  · apply numberDone_numbers _ _ _ safe
    omega
  · exact ⟨by omega, safe⟩

private theorem stringStart_numbers (lim : Limits) (width : Nat) (next : StringNext)
    (byte : UInt8) (widthBound : width ≤ 8) (safe : next.Numbers (scalarLimit lim)) :
    Numbers lim (stringStart lim width next byte) :=
  numberStart_numbers _ _ _ _ _ (by omega) safe

theorem stepByte_numbers (lim : Limits) (state : State) (byte : UInt8)
    (safe : Numbers lim state) : Numbers lim (stepByte lim state byte) := by
  cases state with
  | done value => exact safe
  | failed error => trivial
  | integer use value shift count next =>
      have maximum := scalar_use lim use
      simp only [stepByte]
      split
      · trivial
      · split
        · exact ⟨by omega, safe.2⟩
        · apply numberDone_numbers _ _ _ safe.2
          omega
  | stringHead next => exact stringStart_numbers _ _ _ _ (by decide) safe
  | deltaHead required => exact numberStart_numbers _ _ _ _ _ (by decide) safe
  | stringData huffman remaining reversed next =>
      simp only [stepByte]
      split
      · exact payloadDone_numbers _ _ _ _ safe
      · exact safe
  | head mode =>
      cases mode <;> simp only [stepByte]
      all_goals repeat' first
        | exact numberStart_numbers _ _ _ _ _ (by decide) trivial
        | exact stringStart_numbers _ _ _ _ (by decide) trivial
        | split

theorem feed_numbers (lim : Limits) (state : State) (bytes : Bytes)
    (safe : Numbers lim state) : Numbers lim (feed lim state bytes).1 := by
  induction bytes generalizing state with
  | nil => exact safe
  | cons byte rest ih =>
      simp only [feed]
      split
      · exact safe
      · exact ih _ (stepByte_numbers _ _ _ safe)

def Bounded (lim : Limits) (state : State) : Prop :=
  MemorySafe lim state ∧ AccumulatorSafe lim state ∧ Numbers lim state

theorem feed_bounded (lim : Limits) (state : State) (bytes : Bytes)
    (safe : Bounded lim state) : Bounded lim (feed lim state bytes).1 :=
  ⟨feed_memory _ _ _ safe.1, feed_accumulator _ _ _ safe.2.1, feed_numbers _ _ _ safe.2.2⟩

/-- Feed does not consume past a completed value or error. -/
theorem terminal_retains (lim : Limits) (state : State) (bytes : Bytes)
    (stopped : terminal state = true) : feed lim state bytes = (state, bytes) := by
  cases bytes <;> simp [feed, stopped]

/-- The suffix returned to the caller is an actual suffix of its input.
Together with `feed_meaning`, this records both byte ownership and meaning. -/
theorem feed_suffix (lim : Limits) (state : State) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feed lim state input).2 := by
  induction input generalizing state with
  | nil => exact ⟨[], rfl⟩
  | cons byte rest ih =>
      simp only [feed]
      split
      · exact ⟨[], rfl⟩
      · obtain ⟨consumed, equality⟩ := ih (stepByte lim state byte)
        exact ⟨byte :: consumed, congrArg (List.cons byte) equality⟩

theorem feed_trace (lim : Limits) (state : State) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feed lim state input).2 ∧
      ∀ future, resume lim state (consumed ++ future) = resume lim (feed lim state input).1 future := by
  induction input generalizing state with
  | nil => exact ⟨[], rfl, fun _ => rfl⟩
  | cons byte rest ih =>
      simp only [feed]
      split
      · exact ⟨[], rfl, fun _ => rfl⟩
      · rename_i active
        obtain ⟨consumed, equality, meaning⟩ := ih (stepByte lim state byte)
        refine ⟨byte :: consumed, congrArg (List.cons byte) equality, ?_⟩
        intro future
        rw [List.cons_append, stepByte_meaning lim state byte _ (Bool.eq_false_iff.mpr active)]
        exact meaning future

/-- RFC 9204 sections 2.2.1 and 4.5.1.1: expose the encoded Required Insert
Count before consuming Delta Base. This observation is fixed-size parser state,
not another retained output or a new wire value. -/
def requiredCount : State → Option Nat
  | .deltaHead encoded => some encoded
  | _ => none

/-- Consume a whole borrowed segment up to the RIC boundary. A blocked caller
keeps the returned suffix in its stream window. The ordinary element reader
then resumes from this exact state when the engine admits the dependency.
The former full-prefix-only call could consume Delta Base before the engine
could charge the stream against SETTINGS_QPACK_BLOCKED_STREAMS. -/
def feedRequired (lim : Limits) (state : State) : Bytes → State × Bytes
  | [] => (state, [])
  | byte :: rest =>
      if terminal state || (requiredCount state).isSome then (state, byte :: rest)
      else feedRequired lim (stepByte lim state byte) rest

theorem feedRequired_append (lim : Limits) (state : State) (first second : Bytes) :
    feedRequired lim state (first ++ second) =
      let result := feedRequired lim state first
      feedRequired lim result.1 (result.2 ++ second) := by
  induction first generalizing state with
  | nil => rfl
  | cons byte rest ih =>
      simp only [List.cons_append, feedRequired]
      split
      · rename_i stopped
        simp [feedRequired, stopped]
      · exact ih _

theorem feedRequired_trace (lim : Limits) (state : State) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feedRequired lim state input).2 ∧
      ∀ future, resume lim state (consumed ++ future) =
        resume lim (feedRequired lim state input).1 future := by
  induction input generalizing state with
  | nil => exact ⟨[], rfl, fun _ => rfl⟩
  | cons byte rest ih =>
      simp only [feedRequired]
      split
      · exact ⟨[], rfl, fun _ => rfl⟩
      · rename_i active
        obtain ⟨consumed, source, meaning⟩ := ih (stepByte lim state byte)
        refine ⟨byte :: consumed, congrArg (List.cons byte) source, ?_⟩
        intro future
        have running : terminal state = false :=
          (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr active)).1
        rw [List.cons_append, stepByte_meaning lim state byte _ running]
        exact meaning future

theorem feedRequired_bounded (lim : Limits) (state : State) (input : Bytes)
    (safe : Bounded lim state) : Bounded lim (feedRequired lim state input).1 := by
  induction input generalizing state with
  | nil => exact safe
  | cons byte rest ih =>
      simp only [feedRequired]
      split
      · exact safe
      · exact ih _ ⟨stepByte_memory _ _ _ safe.1, stepByte_accumulator _ _ _ safe.2.1,
          stepByte_numbers _ _ _ safe.2.2⟩

theorem feedRequired_paused (lim : Limits) (encoded : Nat) (input : Bytes) :
    feedRequired lim (.deltaHead encoded) input = (.deltaHead encoded, input) := by
  cases input <;> simp [feedRequired, requiredCount]

/- A section has an external octet boundary supplied by HEADERS or
PUSH_PROMISE. Crossing that boundary cannot be repaired by bytes from the next
frame. Only one prefix or representation result is retained at a time. -/
/-- Select the ordinary element boundary or the earlier Required Insert
Count boundary. This is also the mathematical meaning of extent-limited
reading below. -/
def feedMode (lim : Limits) (required : Bool) (state : State) (input : Bytes) : State × Bytes :=
  if required then feedRequired lim state input else feed lim state input

theorem feedMode_nil (lim : Limits) (required : Bool) (state : State) :
    feedMode lim required state [] = (state, []) := by cases required <;> rfl

theorem feedMode_cons (lim : Limits) (required : Bool) (state : State) (byte : UInt8) (rest : Bytes) :
    feedMode lim required state (byte :: rest) =
      if terminal state || (required && (requiredCount state).isSome) then (state, byte :: rest)
      else feedMode lim required (stepByte lim state byte) rest := by
  cases required <;> simp [feedMode, feed, feedRequired]

theorem feedMode_length (lim : Limits) (required : Bool) (state : State) (input : Bytes) :
    (feedMode lim required state input).2.length ≤ input.length := by
  induction input generalizing state with
  | nil => rw [feedMode_nil]; exact Nat.le_refl _
  | cons byte rest ih =>
      rw [feedMode_cons]
      split
      · exact Nat.le_refl _
      · have := ih (stepByte lim state byte); simp only [List.length_cons]; omega

/-- Read at most the remaining section extent, counting consumed octets as
they are visited. The untouched suffix is shared with the source. There is
no copy, length scan, or concatenation of that suffix at an element boundary. -/
def feedExtent (lim : Limits) (required : Bool) (state : State) : Nat → Bytes → State × Bytes × Nat
  | 0, input => (state, input, 0)
  | _ + 1, [] => (state, [], 0)
  | remaining + 1, byte :: rest =>
      if terminal state || (required && (requiredCount state).isSome) then (state, byte :: rest, 0)
      else
        let result := feedExtent lim required (stepByte lim state byte) remaining rest
        (result.1, result.2.1, result.2.2 + 1)

theorem feedExtent_meaning (lim : Limits) (required : Bool) (state : State) (extent : Nat) (input : Bytes) :
    let fast := feedExtent lim required state extent input
    let reference := feedMode lim required state (input.take extent)
    fast.1 = reference.1 ∧ fast.2.1 = reference.2 ++ input.drop extent ∧
      fast.2.2 = (input.take extent).length - reference.2.length := by
  induction extent generalizing state input with
  | zero => simp [feedExtent, feedMode_nil]
  | succ extent ih =>
      cases input with
      | nil => simp [feedExtent, feedMode_nil]
      | cons byte rest =>
          simp only [feedExtent, List.take_succ_cons, List.drop_succ_cons, feedMode_cons]
          split
          · simp [List.take_append_drop]
          · have tail := ih (stepByte lim state byte) rest
            have suffix := feedMode_length lim required (stepByte lim state byte) (rest.take extent)
            refine ⟨tail.1, tail.2.1, ?_⟩
            simp only [List.length_cons]
            omega

structure Section where
  remaining : Nat
  prefixSeen : Bool := false
  parser : State := .head .prefix
  deriving DecidableEq, Repr

namespace Section

def start (length : Nat) : Section := ⟨length, false, .head .prefix⟩

inductive Status where
  | need | complete
  | value (output : Output)
  | failed (error : Fail)
  deriving DecidableEq, Repr

def status (s : Section) : Status :=
  match s.parser with
  | .done value => .value value
  | .failed error => .failed error
  | .head .representation =>
      if s.remaining = 0 && s.prefixSeen then .complete
      else if s.remaining = 0 then .failed .truncated else .need
  | _ => if s.remaining = 0 then .failed .truncated else .need

def feedReference (lim : Limits) (s : Section) (input : Bytes) : Section × Bytes :=
  let allowed := input.take s.remaining
  let result := Streaming.feed lim s.parser allowed
  ({ s with remaining := s.remaining - (allowed.length - result.2.length), parser := result.1 },
    result.2 ++ input.drop s.remaining)

def feedRequiredReference (lim : Limits) (s : Section) (input : Bytes) : Section × Bytes :=
  let allowed := input.take s.remaining
  let result := Streaming.feedRequired lim s.parser allowed
  ({ s with remaining := s.remaining - (allowed.length - result.2.length), parser := result.1 },
    result.2 ++ input.drop s.remaining)

def feed (lim : Limits) (s : Section) (input : Bytes) : Section × Bytes :=
  let result := feedExtent lim false s.parser s.remaining input
  ({ s with remaining := s.remaining - result.2.2, parser := result.1 }, result.2.1)

def feedRequired (lim : Limits) (s : Section) (input : Bytes) : Section × Bytes :=
  let result := feedExtent lim true s.parser s.remaining input
  ({ s with remaining := s.remaining - result.2.2, parser := result.1 }, result.2.1)

theorem feed_eq_reference (lim : Limits) (s : Section) (input : Bytes) :
    feed lim s input = feedReference lim s input := by
  have meaning := feedExtent_meaning lim false s.parser s.remaining input
  dsimp only [feedMode] at meaning
  simp only [Bool.false_eq_true, ↓reduceIte] at meaning
  simp only [feed, feedReference, meaning.1, meaning.2.1, meaning.2.2]

theorem feedRequired_eq_reference (lim : Limits) (s : Section) (input : Bytes) :
    feedRequired lim s input = feedRequiredReference lim s input := by
  have meaning := feedExtent_meaning lim true s.parser s.remaining input
  dsimp only [feedMode] at meaning
  simp only [↓reduceIte] at meaning
  simp only [feedRequired, feedRequiredReference, meaning.1, meaning.2.1, meaning.2.2]

theorem feedRequired_trace (lim : Limits) (s : Section) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feedRequired lim s input).2 ∧
      ∀ future, resume lim s.parser (consumed ++ future) =
        resume lim (feedRequired lim s input).1.parser future := by
  simp only [feedRequired_eq_reference]
  obtain ⟨consumed, source, meaning⟩ := Streaming.feedRequired_trace lim s.parser (input.take s.remaining)
  refine ⟨consumed, ?_, meaning⟩
  change input = consumed ++ ((Streaming.feedRequired lim s.parser (input.take s.remaining)).2 ++
    input.drop s.remaining)
  rw [← List.append_assoc, ← source, List.take_append_drop]

theorem feedRequired_source (lim : Limits) (s : Section) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feedRequired lim s input).2 ∧
      (feedRequired lim s input).1.remaining + consumed.length = s.remaining := by
  simp only [feedRequired_eq_reference]
  obtain ⟨consumed, source, _⟩ := Streaming.feedRequired_trace lim s.parser (input.take s.remaining)
  refine ⟨consumed, ?_, ?_⟩
  · change input = consumed ++ ((Streaming.feedRequired lim s.parser (input.take s.remaining)).2 ++
      input.drop s.remaining)
    rw [← List.append_assoc, ← source, List.take_append_drop]
  · have lengths := congrArg List.length source
    simp only [List.length_append] at lengths
    have room : (input.take s.remaining).length ≤ s.remaining := by
      simp only [List.length_take]
      exact Nat.min_le_left _ _
    change s.remaining - ((input.take s.remaining).length -
      (Streaming.feedRequired lim s.parser (input.take s.remaining)).2.length) + consumed.length = s.remaining
    omega

/-- Taking a value transfers its ownership to the caller and makes room for
one representation. In particular, an arbitrarily long section never creates
an unbounded list inside the codec. -/
def take (s : Section) : Option Output × Section :=
  match s.parser with
  | .done (.prefix header) =>
      (some (.prefix header), { s with prefixSeen := true, parser := .head .representation })
  | .done (.representation rep) =>
      (some (.representation rep), { s with parser := .head .representation })
  | _ => (none, s)

/-- A terminal input notification must wait behind an already completed
result. It does not turn output backpressure into a truncation error. `status`
still returns that value until it is taken, before exposing completion. -/
def endInput (s : Section) : Except Fail Unit :=
  match s.status with
  | .failed error => .error error
  | current =>
      if s.remaining ≠ 0 then .error .truncated
      else match current with
      | .complete | .value (.prefix _) | .value (.representation _) => .ok ()
      | _ => .error .truncated

theorem feed_remaining (lim : Limits) (s : Section) (input : Bytes) :
    (feed lim s input).1.remaining ≤ s.remaining := Nat.sub_le _ _

theorem feed_source (lim : Limits) (s : Section) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feed lim s input).2 ∧
      (feed lim s input).1.remaining + consumed.length = s.remaining := by
  simp only [feed_eq_reference]
  obtain ⟨consumed, equality⟩ := feed_suffix lim s.parser (input.take s.remaining)
  refine ⟨consumed, ?_, ?_⟩
  · change input = consumed ++ ((Streaming.feed lim s.parser (input.take s.remaining)).2 ++
      input.drop s.remaining)
    rw [← List.append_assoc, ← equality, List.take_append_drop]
  · have lengths := congrArg List.length equality
    simp only [List.length_append] at lengths
    have room : (input.take s.remaining).length ≤ s.remaining := by
      simp only [List.length_take]
      exact Nat.min_le_left _ _
    change s.remaining - ((input.take s.remaining).length -
      (Streaming.feed lim s.parser (input.take s.remaining)).2.length) + consumed.length = s.remaining
    omega

theorem feed_trace (lim : Limits) (s : Section) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feed lim s input).2 ∧
      ∀ future, resume lim s.parser (consumed ++ future) =
        resume lim (feed lim s input).1.parser future := by
  simp only [feed_eq_reference]
  obtain ⟨consumed, equality, meaning⟩ := Streaming.feed_trace lim s.parser (input.take s.remaining)
  refine ⟨consumed, ?_, meaning⟩
  change input = consumed ++ ((Streaming.feed lim s.parser (input.take s.remaining)).2 ++
      input.drop s.remaining)
  rw [← List.append_assoc, ← equality, List.take_append_drop]

theorem feed_memory (lim : Limits) (s : Section) (input : Bytes)
    (safe : MemorySafe lim s.parser) : MemorySafe lim (feed lim s input).1.parser := by
  rw [feed_eq_reference]
  exact Streaming.feed_memory _ _ _ safe

theorem take_memory (lim : Limits) (s : Section) (safe : MemorySafe lim s.parser) :
    MemorySafe lim s.take.2.parser := by
  unfold take
  split <;> first | trivial | exact safe

def Safe (lim : Limits) (extent : Nat) (s : Section) : Prop :=
  s.remaining ≤ extent ∧ Streaming.Bounded lim s.parser

theorem feedRequired_safe {lim : Limits} {extent : Nat} {s : Section}
    (safe : Safe lim extent s) (input : Bytes) : Safe lim extent (feedRequired lim s input).1 := by
  rw [feedRequired_eq_reference]
  exact ⟨Nat.le_trans (Nat.sub_le _ _) safe.1, Streaming.feedRequired_bounded _ _ _ safe.2⟩

theorem start_safe (lim : Limits) (extent : Nat) : Safe lim extent (start extent) :=
  ⟨Nat.le_refl _, trivial, trivial, trivial⟩

theorem feed_safe {lim : Limits} {extent : Nat} {s : Section} (safe : Safe lim extent s) (input : Bytes) :
    Safe lim extent (feed lim s input).1 := by
  rw [feed_eq_reference]
  exact ⟨Nat.le_trans (Nat.sub_le _ _) safe.1, Streaming.feed_bounded _ _ _ safe.2⟩

theorem take_safe {lim : Limits} {extent : Nat} {s : Section} (safe : Safe lim extent s) :
    Safe lim extent s.take.2 := by
  unfold take
  split
  · exact ⟨safe.1, trivial, trivial, trivial⟩
  · exact ⟨safe.1, trivial, trivial, trivial⟩
  · exact safe

inductive Action where
  | feed (input : Bytes)
  | requiredFeed (input : Bytes)
  | take | endInput
  deriving DecidableEq, Repr

inductive Observation where
  | suffix (bytes : Bytes)
  | output (value : Option Output)
  | endInput (result : Except Fail Unit)
  deriving DecidableEq, Repr

def call (lim : Limits) (s : Section) : Action → Observation × Section
  | .feed input => let result := Section.feed lim s input; (.suffix result.2, result.1)
  | .requiredFeed input => let result := Section.feedRequired lim s input; (.suffix result.2, result.1)
  | .take => let result := s.take; (.output result.1, result.2)
  | .endInput => (.endInput s.endInput, s)

theorem call_safe {lim : Limits} {extent : Nat} {s : Section} (safe : Safe lim extent s) (action : Action) :
    Safe lim extent (call lim s action).2 := by
  cases action with
  | feed input => exact feed_safe safe input
  | requiredFeed input => exact feedRequired_safe safe input
  | take => exact take_safe safe
  | endInput => exact safe

def run (lim : Limits) (s : Section) : List Action → Section
  | [] => s
  | action :: rest => run lim (call lim s action).2 rest

theorem run_safe {lim : Limits} {extent : Nat} {s : Section} (safe : Safe lim extent s) (actions : List Action) :
    Safe lim extent (run lim s actions) := by
  induction actions generalizing s with
  | nil => exact safe
  | cons action rest ih => exact ih (call_safe safe action)

theorem every_schedule (lim : Limits) (extent : Nat) (actions : List Action) :
    Safe lim extent (run lim (start extent) actions) := run_safe (start_safe _ _) _

/-- A completed result exerts backpressure even if bytes for another element
are already in the source. No bytes or declared section extent are lost. -/
theorem completed_retains (lim : Limits) (s : Section) (input : Bytes) (out : Output)
    (completed : s.parser = .done out) : feed lim s input = (s, input) := by
  simp only [feed_eq_reference, feedReference, completed, terminal_retains lim (.done out) _ rfl, Nat.sub_self,
    Nat.sub_zero, List.take_append_drop]
  cases s
  simp_all

def sample : Bytes := [0x00, 0x00, 0x31, 0x61, 0x01, 0x62]
def prefixReady := (feed floorLimits (start sample.length) [0x00, 0x00, 0x31]).1
def valueReady := (feed floorLimits prefixReady.take.2 [0x31, 0x61, 0x01, 0x62, 0xff]).1

example : prefixReady.status = .value (.prefix ⟨0, false, 0⟩) ∧ prefixReady.remaining = 4 := by decide
example : (feed floorLimits (start sample.length) [0x00, 0x00, 0x31]).2 = [0x31] := by decide
example : valueReady.status = .value (.representation (.literal true [0x61] [0x62])) := by decide
example : (feed floorLimits prefixReady.take.2 [0x31, 0x61, 0x01, 0x62, 0xff]).2 = [0xff] := by decide
example : valueReady.take.2.endInput = .ok () := by decide
example : valueReady.endInput = .ok () ∧ valueReady.status ≠ .complete := by decide
example : (feed floorLimits (start 1) [0, 0]).1.status = .failed .truncated ∧
    (feed floorLimits (start 1) [0, 0]).2 = [0] := by decide
example : ¬ (start 0).status = .complete := by decide
example : prefixReady.endInput = .error .truncated := by decide
example : ({ remaining := 7, prefixSeen := true, parser := .failed .overLimit } : Section).endInput =
    .error .overLimit := by decide

end Section

theorem feed_length (lim : Limits) (state : State) (bytes : Bytes) :
    (feed lim state bytes).2.length ≤ bytes.length := by
  induction bytes generalizing state with
  | nil => exact Nat.le_refl _
  | cons byte rest ih =>
      simp only [feed]
      split
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih _) (by simp)

/-- A successful representation consumes at least its first octet. This
justifies the reference section loop's byte-count fuel without a new limit. -/
theorem representation_consumes {lim : Limits} {bytes rest : Bytes} {rep : Rep}
    (parsed : parseRep lim bytes = .ok (rep, rest)) : rest.length < bytes.length := by
  cases bytes with
  | nil => cases parsed
  | cons byte bytes =>
      have agrees := read_representation lim (byte :: bytes)
      simp only [parsed, mapResult, read, feed, terminal, Bool.false_eq_true, ite_false] at agrees
      cases hf : feed lim (stepByte lim (.head .representation) byte) bytes with
      | mk state suffix =>
          rw [hf] at agrees
          unfold observe at agrees
          split at agrees
          · cases agrees
            have bound := feed_length lim (stepByte lim (.head .representation) byte) bytes
            rw [hf] at bound
            change suffix.length ≤ bytes.length at bound
            simp only [List.length_cons]
            omega
          · cases agrees

/-- Ghost reference for a section's successive representation results.
The runtime uses `Section` and transfers each result immediately. -/
inductive Representations (lim : Limits) : Bytes → List Rep → Prop where
  | nil : Representations lim [] []
  | cons : parseRep lim bytes = .ok (rep, rest) → Representations lim rest reps →
      Representations lim bytes (rep :: reps)

theorem representations_read {lim : Limits} {bytes : Bytes} {reps : List Rep}
    (parts : Representations lim bytes reps) (fuel : Nat) (enough : bytes.length ≤ fuel) :
    Interface.readRepsAux lim fuel bytes = .ok reps := by
  induction parts generalizing fuel with
  | nil => cases fuel <;> rfl
  | @cons bytes rep rest reps parsed parts ih =>
      have smaller := representation_consumes parsed
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases bytes with
          | nil => cases parsed
          | cons byte bytes =>
              simp only [Interface.readRepsAux, parsed]
              rw [ih fuel (by simp only [List.length_cons] at enough smaller; omega)]

/-- Once the HTTP frame boundary is known, one prefix followed by exactly
these representation results is the original complete `readSection` meaning.
The only history here is the proof witness, not a runtime field. -/
theorem section_read {lim : Limits} {bytes rest : Bytes} {headerValue : Interface.Prefix} {reps : List Rep}
    (header : Interface.readPrefix lim bytes = .ok (headerValue, rest))
    (parts : Representations lim rest reps) : Interface.readSection lim bytes = .ok (headerValue, reps) := by
  simp only [Interface.readSection, header, Interface.readReps]
  rw [representations_read parts rest.length (Nat.le_refl _)]

/-- Whole-input observation of successive incremental representation reads.
The list is ghost output history. It is never a field of `Section`. -/
def readRepresentations (lim : Limits) : Nat → Bytes → Except Fail (List Rep)
  | _, [] => .ok []
  | 0, _ :: _ => .error .truncated
  | fuel + 1, byte :: rest =>
      match read lim .representation (byte :: rest) with
      | .error error => .error error
      | .ok (.representation value, suffix) =>
          match readRepresentations lim fuel suffix with
          | .error error => .error error
          | .ok values => .ok (value :: values)
      | .ok _ => .error .truncated

theorem readRepresentations_eq (lim : Limits) (fuel : Nat) (bytes : Bytes) :
    readRepresentations lim fuel bytes = Interface.readRepsAux lim fuel bytes := by
  induction fuel generalizing bytes with
  | zero => cases bytes <;> rfl
  | succ fuel ih =>
      cases bytes with
      | nil => rfl
      | cons byte rest =>
          simp only [readRepresentations, read_representation, Interface.readRepsAux]
          cases parseRep lim (byte :: rest) with
          | error error => rfl
          | ok result =>
              rcases result with ⟨value, suffix⟩
              simp only [mapResult, ih]

def readSection (lim : Limits) (bytes : Bytes) : Except Fail (Interface.Prefix × List Rep) :=
  match read lim .prefix bytes with
  | .error error => .error error
  | .ok (.prefix header, rest) =>
      match readRepresentations lim rest.length rest with
      | .error error => .error error
      | .ok values => .ok (header, values)
  | .ok _ => .error .truncated

/-- The incremental components give exactly the old whole-section parser
for all input, including malformed prefixes and partial final representations. -/
theorem readSection_eq (lim : Limits) (bytes : Bytes) :
    readSection lim bytes = Interface.readSection lim bytes := by
  simp only [readSection, read_prefix, Interface.readSection]
  cases Interface.readPrefix lim bytes with
  | error error => rfl
  | ok result =>
      rcases result with ⟨header, rest⟩
      simp only [mapResult, readRepresentations_eq, Interface.readReps]

example : readSection floorLimits Section.sample =
    .ok (⟨0, false, 0⟩, [.literal true [0x61] [0x62]]) := by decide
example : readSection floorLimits [0, 0, 0xff] = .error .truncated := by decide

namespace Section

/-- Limits are fixed at construction, so calls cannot reinterpret a partial
element under a different integer or string limit. The engine supplies the
actual frame payload extent after removing any PUSH_PROMISE push ID. -/
structure Reader (σ : Type) where
  start : Limits → Nat → σ
  feed : σ → Bytes → σ × Bytes
  feedRequired : σ → Bytes → σ × Bytes
  take : σ → Option Output × σ
  status : σ → Status
  endInput : σ → Except Fail Unit
  limits : σ → Limits
  view : σ → Section

structure Obligations {σ : Type} (reader : Reader σ) : Prop where
  start : ∀ lim length, reader.view (reader.start lim length) = Section.start length ∧
    reader.limits (reader.start lim length) = lim
  feed : ∀ state input,
    let actual := reader.feed state input
    let expected := Section.feed (reader.limits state) (reader.view state) input
    reader.view actual.1 = expected.1 ∧ actual.2 = expected.2 ∧
      reader.limits actual.1 = reader.limits state
  feedRequired : ∀ state input,
    let actual := reader.feedRequired state input
    let expected := Section.feedRequired (reader.limits state) (reader.view state) input
    reader.view actual.1 = expected.1 ∧ actual.2 = expected.2 ∧
      reader.limits actual.1 = reader.limits state
  take : ∀ state,
    let actual := reader.take state
    let expected := Section.take (reader.view state)
    actual.1 = expected.1 ∧ reader.view actual.2 = expected.2 ∧
      reader.limits actual.2 = reader.limits state
  status : ∀ state, reader.status state = (reader.view state).status
  endInput : ∀ state, reader.endInput state = (reader.view state).endInput

def reference : Reader (Limits × Section) where
  start := fun lim length => (lim, Section.start length)
  feed := fun state input =>
    let result := Section.feed state.1 state.2 input
    ((state.1, result.1), result.2)
  feedRequired := fun state input =>
    let result := Section.feedRequired state.1 state.2 input
    ((state.1, result.1), result.2)
  take := fun state =>
    let result := state.2.take
    (result.1, (state.1, result.2))
  status := fun state => state.2.status
  endInput := fun state => state.2.endInput
  limits := Prod.fst
  view := Prod.snd

theorem reference_meets : Obligations reference :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩

/-- Ghost execution between two result transfers. Calls may contain any
chunk, including repeated calls while the result slot is occupied. The sole
input premise is the caller-visible returned suffix, not parsing correctness. -/
inductive ElementRun (lim : Limits) : Section → Bytes → Section → Prop where
  | nil (s : Section) : ElementRun lim s [] s
  | feed {start current next : Section} {accepted input consumed suffix : Bytes} :
      ElementRun lim start accepted current →
      Section.feed lim current input = (next, suffix) → input = consumed ++ suffix →
      ElementRun lim start (accepted ++ consumed) next
  | requiredFeed {start current next : Section} {accepted input consumed suffix : Bytes} :
      ElementRun lim start accepted current →
      Section.feedRequired lim current input = (next, suffix) → input = consumed ++ suffix →
      ElementRun lim start (accepted ++ consumed) next

theorem ElementRun.meaning {lim : Limits} {start final : Section} {accepted : Bytes}
    (run : ElementRun lim start accepted final) (future : Bytes) :
    resume lim start.parser (accepted ++ future) = resume lim final.parser future := by
  induction run generalizing future with
  | nil => rfl
  | @feed current next accepted input consumed suffix run fed split ih =>
      obtain ⟨used, source, meaning⟩ := Section.feed_trace lim current input
      rw [fed] at source meaning
      have same : used = consumed := List.append_cancel_right (source.symm.trans split)
      subst used
      rw [List.append_assoc, ih]
      exact meaning future
  | @requiredFeed current next accepted input consumed suffix run fed split ih =>
      obtain ⟨used, source, meaning⟩ := Section.feedRequired_trace lim current input
      rw [fed] at source meaning
      have same : used = consumed := List.append_cancel_right (source.symm.trans split)
      subst used
      rw [List.append_assoc, ih]
      exact meaning future

theorem ElementRun.extent {lim : Limits} {start final : Section} {accepted : Bytes}
    (run : ElementRun lim start accepted final) :
    final.remaining + accepted.length = start.remaining := by
  induction run with
  | nil => simp
  | @feed current next accepted input consumed suffix run fed split ih =>
      obtain ⟨used, source, count⟩ := Section.feed_source lim current input
      rw [fed] at source count
      simp only at count
      have same : used = consumed := List.append_cancel_right (source.symm.trans split)
      subst used
      simp only [List.length_append]
      omega
  | @requiredFeed current next accepted input consumed suffix run fed split ih =>
      obtain ⟨used, source, count⟩ := Section.feedRequired_source lim current input
      rw [fed] at source count
      simp only at count
      have same : used = consumed := List.append_cancel_right (source.symm.trans split)
      subst used
      simp only [List.length_append]
      omega

private theorem take_prefix {s next : Section} {header : Interface.Prefix}
    (taken : s.take = (some (.prefix header), next)) :
    s.parser = .done (.prefix header) ∧ next.parser = .head .representation ∧
      next.remaining = s.remaining := by
  unfold take at taken
  split at taken <;> simp_all
  cases taken.2
  exact ⟨rfl, rfl⟩

private theorem take_representation {s next : Section} {rep : Rep}
    (taken : s.take = (some (.representation rep), next)) :
    s.parser = .done (.representation rep) ∧ next.parser = .head .representation ∧
      next.remaining = s.remaining := by
  unfold take at taken
  split at taken <;> simp_all
  cases taken.2
  exact ⟨rfl, rfl⟩

/-- Ghost output history after the section prefix. Every transfer is an
actual `take`, and every consumed segment is an actual `feed` execution. -/
inductive RepresentationsRun (lim : Limits) : Section → List Rep → Bytes → Section → Prop where
  | nil (s : Section) : RepresentationsRun lim s [] [] s
  | cons {start ready next final : Section} {value : Rep} {values : List Rep} {piece rest : Bytes} :
      start.parser = .head .representation →
      ElementRun lim start piece ready →
      ready.take = (some (.representation value), next) →
      RepresentationsRun lim next values rest final →
      RepresentationsRun lim start (value :: values) (piece ++ rest) final

theorem RepresentationsRun.meaning {lim : Limits} {start final : Section} {values : List Rep} {bytes : Bytes}
    (run : RepresentationsRun lim start values bytes final) : Representations lim bytes values := by
  induction run with
  | nil => exact .nil
  | @cons start ready next final value values piece rest head segment taken tail ih =>
      have meaning := segment.meaning rest
      rw [head, (take_representation taken).1] at meaning
      simp only [resume] at meaning
      apply Representations.cons (rest := rest) _ ih
      cases parsed : parseRep lim (piece ++ rest) with
      | error error => simp [parsed, mapResult] at meaning
      | ok pair =>
          rcases pair with ⟨rep, suffix⟩
          simp only [parsed, mapResult, Except.ok.injEq, Prod.mk.injEq, Output.representation.injEq] at meaning
          rcases meaning with ⟨rfl, rfl⟩
          rfl

theorem RepresentationsRun.extent {lim : Limits} {start final : Section} {values : List Rep} {bytes : Bytes}
    (run : RepresentationsRun lim start values bytes final) :
    final.remaining + bytes.length = start.remaining := by
  induction run with
  | nil => simp
  | cons head segment taken tail ih =>
      have segmentExtent := segment.extent
      have same := (take_representation taken).2.2
      simp only [List.length_append]
      omega

structure CompletedRun (lim : Limits) (length : Nat) (header : Interface.Prefix)
    (values : List Rep) (bytes : Bytes) where
  ready : Section
  next : Section
  final : Section
  prefixBytes : Bytes
  representationBytes : Bytes
  headerRun : ElementRun lim (Section.start length) prefixBytes ready
  headerTake : ready.take = (some (.prefix header), next)
  representations : RepresentationsRun lim next values representationBytes final
  complete : final.status = .complete
  bytes_eq : bytes = prefixBytes ++ representationBytes

/-- Every completed section schedule, at arbitrary chunk boundaries and
with arbitrary calls blocked by its result slot, has the original meaning.
The accepted input history and output list are ghosts of this theorem. -/
theorem CompletedRun.meaning {lim : Limits} {length : Nat} {header : Interface.Prefix}
    {values : List Rep} {bytes : Bytes} (run : CompletedRun lim length header values bytes) :
    Interface.readSection lim bytes = .ok (header, values) := by
  have prefixMeaning := run.headerRun.meaning run.representationBytes
  rw [(take_prefix run.headerTake).1] at prefixMeaning
  simp only [Section.start, resume] at prefixMeaning
  rw [run.bytes_eq]
  apply section_read (rest := run.representationBytes) _ run.representations.meaning
  cases parsed : Interface.readPrefix lim (run.prefixBytes ++ run.representationBytes) with
  | error error => simp [parsed, mapResult] at prefixMeaning
  | ok pair =>
      rcases pair with ⟨value, suffix⟩
      simp only [parsed, mapResult, Except.ok.injEq, Prod.mk.injEq, Output.prefix.injEq] at prefixMeaning
      rcases prefixMeaning with ⟨rfl, rfl⟩
      rfl

theorem CompletedRun.extent {lim : Limits} {length : Nat} {header : Interface.Prefix}
    {values : List Rep} {bytes : Bytes} (run : CompletedRun lim length header values bytes) :
    bytes.length = length := by
  have headerExtent := run.headerRun.extent
  have representationExtent := run.representations.extent
  have transfer := (take_prefix run.headerTake).2.2
  have ended : run.final.remaining = 0 := by
    have complete := run.complete
    unfold status at complete
    split at complete <;> try cases complete
    all_goals split at complete <;> simp_all
    all_goals split at complete <;> cases complete
  rw [run.bytes_eq, List.length_append]
  simp only [Section.start] at headerExtent
  omega

set_option maxRecDepth 4096 in
/-- A concrete completed schedule splits both the prefix and a literal,
repeats a feed while the prefix result is occupied, and retains the octet
after the section. Its transcript is proof data only. -/
def completedSample : CompletedRun floorLimits 6 ⟨0, false, 0⟩
    [.literal true [0x61] [0x62]] sample where
  ready := prefixReady
  next := prefixReady.take.2
  final := valueReady.take.2
  prefixBytes := [0, 0]
  representationBytes := [0x31, 0x61, 0x01, 0x62]
  headerRun := by
    have first := ElementRun.feed (lim := floorLimits) (input := [0]) (consumed := [0]) (suffix := [])
      (ElementRun.nil (start 6)) rfl rfl
    have second := ElementRun.feed (input := [0, 0x31]) (consumed := [0]) (suffix := [0x31]) first rfl rfl
    have blocked := ElementRun.feed (input := [0x31]) (consumed := []) (suffix := [0x31]) second rfl rfl
    exact blocked
  headerTake := rfl
  representations := by
    apply RepresentationsRun.cons (ready := valueReady) (next := valueReady.take.2)
      (piece := [0x31, 0x61, 0x01, 0x62]) (rest := []) rfl
    · have first := ElementRun.feed (lim := floorLimits) (input := [0x31, 0x61])
        (consumed := [0x31, 0x61]) (suffix := []) (ElementRun.nil prefixReady.take.2) rfl rfl
      exact ElementRun.feed (input := [0x01, 0x62, 0xff]) (consumed := [0x01, 0x62])
        (suffix := [0xff]) first rfl rfl
    · rfl
    · exact .nil _
  complete := rfl
  bytes_eq := rfl

example : Interface.readSection floorLimits sample =
    .ok (⟨0, false, 0⟩, [.literal true [0x61] [0x62]]) := completedSample.meaning

/-- The actual early-count call stops even when Delta Base and a literal
are already available in the same segment. Later calls retain the old complete
section meaning; no synthetic parsed-prefix premise is introduced. -/
def requiredSample : CompletedRun floorLimits 6 ⟨0, false, 0⟩
    [.literal true [0x61] [0x62]] sample :=
  { completedSample with
    headerRun := by
      have first := ElementRun.requiredFeed (lim := floorLimits)
        (input := [0, 0, 0x31, 0x61]) (consumed := [0]) (suffix := [0, 0x31, 0x61])
        (ElementRun.nil (start 6)) rfl rfl
      exact ElementRun.feed (input := [0, 0x31]) (consumed := [0]) (suffix := [0x31]) first rfl rfl }

example : Interface.readSection floorLimits sample =
    .ok (⟨0, false, 0⟩, [.literal true [0x61] [0x62]]) := requiredSample.meaning

example : feedRequired floorLimits (start 6) [0, 0, 0x31, 0x61] =
    (⟨5, false, .deltaHead 0⟩, [0, 0x31, 0x61]) := by decide

/-- A multi-octet RIC remains partial until its terminating octet. Delta
Base is never stolen from the provider's returned suffix. -/
example : feedRequired floorLimits (start 4) [0xff] =
    (⟨3, false, .integer .requiredInsertCount 255 0 0 .required⟩, []) := by decide

example : feedRequired floorLimits (feedRequired floorLimits (start 4) [0xff]).1 [1, 0, 0xc1] =
    (⟨2, false, .deltaHead 256⟩, [0, 0xc1]) := by decide

example : ¬ (feedRequired floorLimits (start 6) [0, 0, 0x31, 0x61]).2 = [0x31, 0x61] := by decide

example : ¬ Nonempty (CompletedRun floorLimits 7 ⟨0, false, 0⟩
    [.literal true [0x61] [0x62]] sample) := by
  rintro ⟨run⟩
  have length := run.extent
  change 6 = 7 at length
  cases length

end Section

/-- The implementation keeps a parser state, not a growing transcript.
Source ownership of the suffix is explicit. The HTTP driver only calls `feed`
after reserving the result slot and the string storage described by its limits.
It keeps those limits fixed for an element. Physical admission must also cover
the Huffman decoder's bounded workspace; `MemorySafe` counts retained state. -/
structure Reader (σ : Type) where
  start : Mode → σ
  feed : Limits → σ → Bytes → σ × Bytes
  finish : σ → Except Fail Output
  view : σ → State

structure ReaderObligations {σ : Type} (reader : Reader σ) : Prop where
  start : ∀ mode, reader.view (reader.start mode) = .head mode
  feed : ∀ lim state input,
    let actual := reader.feed lim state input
    let expected := feed lim (reader.view state) input
    reader.view actual.1 = expected.1 ∧ actual.2 = expected.2
  finish : ∀ state, reader.finish state = finish (reader.view state)

def referenceReader : Reader State where
  start := .head
  feed := feed
  finish := finish
  view := id

theorem referenceReader_meets : ReaderObligations referenceReader :=
  ⟨fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem reader_memory {σ : Type} {reader : Reader σ} (correct : ReaderObligations reader)
    (lim : Limits) (state : σ) (input : Bytes) (safe : MemorySafe lim (reader.view state)) :
    MemorySafe lim (reader.view (reader.feed lim state input).1) := by
  rw [(correct.feed lim state input).1]
  exact feed_memory _ _ _ safe

theorem reader_meaning {σ : Type} {reader : Reader σ} (correct : ReaderObligations reader)
    (lim : Limits) (state : σ) (input future : Bytes) :
    resume lim (reader.view state) (input ++ future) =
      resume lim (reader.view (reader.feed lim state input).1)
        ((reader.feed lim state input).2 ++ future) := by
  rw [(correct.feed lim state input).1, (correct.feed lim state input).2]
  exact feed_meaning _ _ _ _

/-! ### Emission under output backpressure

The remaining bytes below are a mathematical cursor meaning. A Rust writer
retains an immutable input span, encoding choices and offsets, not a duplicate
of a materialized encoded section. Each positive-room call emits the available
prefix. No eventual output is promised without calls and room. `Encoding`
keeps the original codec meanings, including nonminimal integers and either
Huffman choice. A field section is never required to fit in one output buffer.
-/

inductive WriteInput where
  | encoder (value : EncoderInstr)
  | decoder (value : DecoderInstr)
  | section (maximum required base : Nat) (representations : List Rep)
  deriving DecidableEq, Repr

def Encoding : WriteInput → Bytes → Prop
  | .encoder value, bytes => EncoderInstrOctets value bytes
  | .decoder value, bytes => DecoderInstrOctets value bytes
  | .section maximum required base values, bytes => Interface.SectionOctets maximum required base values bytes

def emit (remaining : Bytes) (room : Nat) : Bytes × Bytes :=
  (remaining.take room, remaining.drop room)

theorem emit_conserves (remaining : Bytes) (room : Nat) :
    (emit remaining room).1 ++ (emit remaining room).2 = remaining := List.take_append_drop _ _

theorem emit_room (remaining : Bytes) (room : Nat) : (emit remaining room).1.length ≤ room := by
  simp only [emit, List.length_take]
  exact Nat.min_le_left _ _

def emitSchedule (remaining : Bytes) : List Nat → Bytes × Bytes
  | [] => ([], remaining)
  | room :: rest =>
      let part := emit remaining room
      let later := emitSchedule part.2 rest
      (part.1 ++ later.1, later.2)

theorem emitSchedule_conserves (remaining : Bytes) (rooms : List Nat) :
    (emitSchedule remaining rooms).1 ++ (emitSchedule remaining rooms).2 = remaining := by
  induction rooms generalizing remaining with
  | nil => rfl
  | cons room rest ih =>
      simp only [emitSchedule, List.append_assoc]
      rw [ih]
      exact emit_conserves _ _

theorem emitSchedule_exact {input : WriteInput} {bytes : Bytes} (encoded : Encoding input bytes)
    (rooms : List Nat) (drained : (emitSchedule bytes rooms).2 = []) :
    Encoding input (emitSchedule bytes rooms).1 := by
  have same := emitSchedule_conserves bytes rooms
  rw [drained, List.append_nil] at same
  rw [same]
  exact encoded

structure Writer (σ : Type) where
  emit : σ → Nat → Bytes × σ
  remaining : σ → Bytes

/-- Start admission supplies `Encoding input (writer.remaining state)`.
These are the obligations for every output call thereafter. This splits
codec encoding choice from output scheduling without weakening either. -/
structure WriterObligations {σ : Type} (writer : Writer σ) : Prop where
  emit : ∀ state room,
    let actual := writer.emit state room
    actual.1 = (writer.remaining state).take room ∧
      writer.remaining actual.2 = (writer.remaining state).drop room

def referenceWriter : Writer Bytes where
  emit := emit
  remaining := id

theorem referenceWriter_meets : WriterObligations referenceWriter :=
  ⟨fun _ _ => ⟨rfl, rfl⟩⟩

/-- Actual successive calls of an implementation's writer. The accumulated
output here is ghost trace data, not a runtime queue. -/
def Writer.run {σ : Type} (writer : Writer σ) : σ → List Nat → Bytes × σ
  | state, [] => ([], state)
  | state, room :: rooms =>
    let current := writer.emit state room
    let later := writer.run current.2 rooms
    (current.1 ++ later.1, later.2)

/-- The implementation's actual calls, including zero-room calls, have the
same exact prefix and remaining-byte meaning as the reference schedule. -/
theorem Writer.run_view {σ : Type} {writer : Writer σ} (correct : WriterObligations writer)
    (state : σ) (rooms : List Nat) :
    (writer.run state rooms).1 = (emitSchedule (writer.remaining state) rooms).1 ∧
    writer.remaining (writer.run state rooms).2 = (emitSchedule (writer.remaining state) rooms).2 := by
  induction rooms generalizing state with
  | nil => exact ⟨rfl, rfl⟩
  | cons room rooms ih =>
    have step := correct.emit state room
    have tail := ih (writer.emit state room).2
    simp only [Writer.run, emitSchedule]
    rw [tail.1, tail.2, step.1, step.2]
    exact ⟨rfl, rfl⟩

theorem Writer.run_conserves {σ : Type} {writer : Writer σ} (correct : WriterObligations writer)
    (state : σ) (rooms : List Nat) :
    (writer.run state rooms).1 ++ writer.remaining (writer.run state rooms).2 = writer.remaining state := by
  rw [(Writer.run_view correct state rooms).1, (Writer.run_view correct state rooms).2]
  exact emitSchedule_conserves _ _

theorem Writer.run_exact {σ : Type} {writer : Writer σ} (correct : WriterObligations writer)
    (state : σ) (rooms : List Nat) {input : WriteInput}
    (admitted : Encoding input (writer.remaining state))
    (finished : writer.remaining (writer.run state rooms).2 = []) :
    Encoding input (writer.run state rooms).1 := by
  have same := Writer.run_conserves correct state rooms
  rw [finished, List.append_nil] at same
  rw [same]
  exact admitted

example : referenceWriter.run [0x3f, 0xbd, 0x01] [0, 1, 0, 1, 1] =
    ([0x3f, 0xbd, 0x01], []) := by decide

example : (referenceWriter.run [0x3f, 0xbd, 0x01] [0, 1]).2 = [0xbd, 0x01] ∧
    ¬(referenceWriter.run [0x3f, 0xbd, 0x01] [0, 1]).2 = [] := by decide

example : emitSchedule [0x3f, 0xbd, 0x01] [0, 1, 0, 1, 1] = ([0x3f, 0xbd, 0x01], []) := by decide

example : ¬ (emit [0x3f, 0xbd, 0x01] 1).1 = [0x3f, 0xbd] := by decide

example : Encoding (.encoder (.setCapacity 220)) [0x3f, 0xbd, 0x01] :=
  ⟨floorLimits, by decide⟩

private def smallStrings : Limits := { floorLimits with maxStringLength := 3 }

/-- RFC 9204 Appendix B.2 starts with capacity 220, encoded as 3f bd 01.
The second input contains the start of the next instruction, retained exactly. -/
example : feed floorLimits (.head .encoder) [0x3f] =
    (.integer .capacity 31 0 0 .capacity, []) := by decide

example : feed floorLimits (.integer .capacity 31 0 0 .capacity) [0xbd, 0x01, 0xc0] =
    (.done (.encoder (.setCapacity 220)), [0xc0]) := by decide

example : feed floorLimits (.head .encoder) [0x41, 0x61, 0x01, 0x62, 0x20] =
    (.done (.encoder (.insertLiteral [0x61] [0x62])), [0x20]) := by decide

example : feed floorLimits (.head .decoder) [0xff, 0x01, 0x00] =
    (.done (.decoder (.sectionAck 128)), [0x00]) := by decide

example : read floorLimits .decoder (DecoderInstr.sectionAck (2 ^ 62 - 1)).encode =
    .ok (.decoder (.sectionAck (2 ^ 62 - 1)), []) := by decide +kernel

example : read floorLimits .decoder (DecoderInstr.sectionAck (2 ^ 62)).encode =
    .error .overLimit := by decide +kernel

example : feed floorLimits (.head .prefix) [0x00, 0x80, 0xc1] =
    (.done (.prefix ⟨0, true, 0⟩), [0xc1]) := by decide

example : feed floorLimits (.head .representation) [0x31, 0x61, 0x01, 0x62] =
    (.done (.representation (.literal true [0x61] [0x62])), []) := by decide

example : finish (feed floorLimits (.head .decoder) [0xff, 0x80]).1 = .error .truncated := by decide

example : feed smallStrings (.head .encoder) [0x44, 0x61] =
    (.failed .overLimit, [0x61]) := by decide

/-- An EOS code is not a string character, RFC 7541 section 5.2.
Ending a string is different from waiting for its remaining payload bytes. -/
example : finish (feed floorLimits (.head .encoder) [0x64, 0xff, 0xff, 0xff]).1 =
    .error .truncated := by decide

example : finish (feed floorLimits (.head .encoder) [0x64, 0xff, 0xff, 0xff, 0xff]).1 =
    .error .badHuffman := by decide +kernel

example : feed floorLimits (.head .decoder) ([0xff] ++ List.replicate 9 0x80 ++ [0x00, 0x01]) =
    (.failed .overLimit, [0x01]) := by decide

#print axioms feed_append
#print axioms terminal_retains
#print axioms stepByte_meaning
#print axioms feed_meaning
#print axioms read_encoder
#print axioms read_decoder
#print axioms read_prefix
#print axioms read_representation
#print axioms feed_memory
#print axioms referenceReader_meets
#print axioms emitSchedule_exact
#print axioms referenceWriter_meets
#print axioms Writer.run_view
#print axioms Writer.run_exact
#print axioms feed_accumulator
#print axioms Section.feed_memory
#print axioms Section.completed_retains
#print axioms Section.feed_source
#print axioms Section.reference_meets
#print axioms readSection_eq
#print axioms Section.CompletedRun.meaning
#print axioms Section.CompletedRun.extent
#print axioms feed_bounded
#print axioms Section.every_schedule
#print axioms Section.completedSample
#print axioms feedRequired_trace
#print axioms feedRequired_append
#print axioms feedRequired_bounded
#print axioms Section.feedRequired_source
#print axioms Section.feedRequired_safe
#print axioms Section.requiredSample

end Streaming

end Qpack
