# Bounded canonical JSON and unpadded base64url

`JsonProtoSpec.Rfc.JsonText` gives the RFC 8259 grammar for UTF-8 interchange.
It admits any top-level JSON value, arbitrary JSON number lexemes, and the
code unit escapes and duplicate names the grammar permits. `IJsonText` adds
the mandatory RFC 7493 rules, including equality after unescaping for object
member names. `Interface` and `InterfaceLexical` state the codec's bounded
domain and canonical spelling.

## JSON profile

The general decoder accepts a complete RFC 8259 JSON value within the profile. A
root may be any JSON value. Outside strings it accepts only the four JSON
whitespace bytes. A leading byte-order mark, trailing values, comments, unpaired
surrogate escapes and raw string controls are rejected. Strings and names use
valid UTF-8 and exclude Unicode noncharacters. Escapes are resolved before
testing name equality or decoded string length. Unicode normalization is never
applied. Duplicate names are rejected within the same object, including
different spellings of the same decoded name.

Numbers have exact decimal semantics. Zero has a single meaning regardless of
input sign, fractional zeros or exponent. The absolute value of a nonzero
number must lie in the closed interval from `2^-1074` to
`(2^53 - 1) * 2^971`. The magnitude restriction is a profile rule motivated by
the binary64 interoperability advice. Decimal precision is preserved without
binary64 rounding. JSON strings can carry values outside that numeric range.

The canonical decoder additionally requires this wire spelling.

- No whitespace outside strings.
- Object names appear in strictly increasing lexicographic order of their
  decoded Unicode scalar values. This applies recursively. Arrays retain
  their item order.
- Quotes, backslashes and the five short control escapes use their two-byte
  escapes. Other controls U+0000 through U+001F use lowercase `\u00xx`.
  Every other permitted character appears as literal UTF-8.
- Zero is `0`. A nonzero number has an optional minus sign, a single nonzero
  integer digit and, when needed, a decimal point followed by digits ending in
  a nonzero digit. A nonzero adjusted exponent is written after lowercase
  `e`, with an optional minus sign and no leading zeros. For example,
  `1200` becomes `1.2e3` and `0.010300` becomes `1.03e-2`.

These canonical rules borrow the JCS string spelling and whitespace choices.
They use scalar-value order and exact decimal normalization, so the format is
distinct from JCS's UTF-16 order and ECMAScript number serialization.
Every consumer that interprets a canonical number must apply the profile's
exact decimal semantics for the uniqueness theorem to apply. For example,
`9.007199254740993e15` denotes the integer `9007199254740993` in this profile.
An IEEE binary64 consumer rounds it to `9007199254740992`. RFC 7493 §2.2
specifically cautions about integers outside the safe exact range.

## Limits and results

The byte limit covers the complete input, including permitted whitespace.
Depth counts open arrays and objects. A scalar root has depth zero and an
empty root container has depth one. The member limit applies to each object
independently. The string limit counts decoded UTF-8 bytes in both names and
string values. The fixed value capacity counts the root, every array item and
every object member value. A name occupies a span in its associated value node.
Equal-to-limit values are permitted.

The indexed document retains the source bytes. Object traversal follows
decoded name order. Array traversal follows source order. Canonical encoding
writes to the caller's buffer and is subject to the same byte limit. If the
canonical result exceeds the byte limit or the caller's buffer, encoding
returns an error and may have written a prefix of the output.
RFC 8259 §9 permits size, nesting, number and string limits. The value and
member limits further bound the size of the indexed container structure.

## Requirement mapping

| Requirement | Profile rule or proof | Source |
| --- | --- | --- |
| Literal names are lowercase and numbers use JSON syntax. Invalid number spellings, including NaN and infinity, are forbidden. | `ReadsOf`, `rfcTokens`, `rfcNumber` | [RFC 8259 §3](https://www.rfc-editor.org/rfc/rfc8259.html#section-3), [§6](https://www.rfc-editor.org/rfc/rfc8259.html#section-6) |
| Object member names should be unique. | `Rfc.RecommendedUniqueNames` states the recommendation for RFC 8259. `Rfc.IJsonValue.object` requires distinct decoded names for I-JSON. | [RFC 8259 §4](https://www.rfc-editor.org/rfc/rfc8259.html#section-4), [RFC 7493 §2.3](https://www.rfc-editor.org/rfc/rfc7493.html#section-2.3) |
| Quotes, backslash and code points U+0000 through U+001F must be escaped in strings. | `rfcQuoted` in `Lexical.lean`. | [RFC 8259 §7](https://www.rfc-editor.org/rfc/rfc8259.html#section-7) |
| Open-system interchange uses UTF-8. Senders must omit a BOM. Receivers may disregard an initial BOM. | `Rfc.JsonText` gives the UTF-8 grammar and generator rule. `Rfc.AfterIgnoringBom` gives the optional receiver case. This codec refuses a BOM. | [RFC 8259 §8.1](https://www.rfc-editor.org/rfc/rfc8259.html#section-8.1) |
| Parsers must accept the grammar subject to the permitted implementation limits. Generators must conform to the grammar. | `Rfc.JsonText` gives the unbounded grammar. `General` defines the bounded profile using `Document` and `Within`. `Canonicalizes` requires a complete canonical document with equivalent meaning. | [RFC 8259 §9](https://www.rfc-editor.org/rfc/rfc8259.html#section-9), [§10](https://www.rfc-editor.org/rfc/rfc8259.html#section-10) |
| I-JSON requires UTF-8 and forbids surrogates and noncharacters in object names and strings inside arrays and objects. | `Rfc.IJsonText`, `Rfc.decodeAtoms` and `Rfc.InteroperableText`. The interface's `FitsString` applies the same rule to scalar root strings. | [RFC 7493 §2.1](https://www.rfc-editor.org/rfc/rfc7493.html#section-2.1) |
| I-JSON forbids duplicate decoded object names. Object member order has no effect on meaning. | `Rfc.IJsonValue.object`, `Rfc.ijson_names_distinct` and `Equivalent`. | [RFC 7493 §2.3](https://www.rfc-editor.org/rfc/rfc7493.html#section-2.3) |
| I-JSON senders should avoid numbers exceeding binary64 magnitude or precision. | The interface's `Decimal.interoperable` bounds magnitude exactly and retains exact decimal precision. | [RFC 7493 §2.2](https://www.rfc-editor.org/rfc/rfc7493.html#section-2.2) |
| Designers should prefer top-level objects and arrays for legacy peers. | `Rfc.RecommendedRoot`. The interface accepts all root kinds. | [RFC 7493 §4.1](https://www.rfc-editor.org/rfc/rfc7493.html#section-4.1) |
| Canonical strings use the JCS string spelling: `\b`, `\t`, `\n`, `\f`, `\r`, `\"` and `\\`, lowercase `\u00xx` for the other controls, and every other code point as is. Canonical output has no whitespace between tokens and preserves array order. Number spelling and member order are this profile's own and are not the JCS rules of §3.2.2.3 and §3.2.3. | `canonicalTokens`, `Fits.object` and `equivalent_ordered_arrays`. | [RFC 8785 §3.2.1](https://www.rfc-editor.org/rfc/rfc8785.html#section-3.2.1), [§3.2.2.2](https://www.rfc-editor.org/rfc/rfc8785.html#section-3.2.2.2) |
| JWS base64url uses the URL-safe alphabet without padding, line breaks or whitespace. | `Base64.symbol` defines `A–Z a–z 0–9 - _`. `Base64.unpack` rejects lengths congruent to one modulo four. | [RFC 7515 §2](https://www.rfc-editor.org/rfc/rfc7515.html#section-2), [Appendix C](https://www.rfc-editor.org/rfc/rfc7515.html#appendix-C), [RFC 4648 §5](https://www.rfc-editor.org/rfc/rfc4648.html#section-5) |
| Decoders must refuse bytes outside the alphabet unless the referring specification allows them. | `Base64.digit` and `Base64.sextet_refines`. | [RFC 4648 §3.3](https://www.rfc-editor.org/rfc/rfc4648.html#section-3.3) |
| Encoders must set unused pad bits to zero. Decoders may reject nonzero pad bits. | `Base64.encode` zeros unused bits. `Base64.unpack` rejects nonzero unused bits in a two- or three-symbol tail. | [RFC 4648 §3.5](https://www.rfc-editor.org/rfc/rfc4648.html#section-3.5) |

The JSON token grammar is a relation on tokens, value and unconsumed suffix.
`reads_unique` proves that two derivations with the same input and production
have the same value and suffix. `canonical_unique` lifts that result to
accepted bytes. `reads_work` counts each structural production and bounds a
complete parse by fewer than two productions per token. `readDocument_iff`
and `readDocument_refuses` prove that the bounded grammar recognizer accepts
every document and refuses every other token sequence.
`within_array_bound` and `within_object_bounds` account for child nodes and
per-object members. `equivalent_canonical_object_order` proves that
semantically equivalent canonical objects have identical decoded name order.
`accepts_refines_ijson` proves that either bounded acceptance mode satisfies
the RFC wire rules on the same bytes. Its `RfcMeaning` witness preserves
decoded names and strings, exact decimals, and container source order.
`Examples.lean` checks a bounded nested document and cases for number
normalization, exponent bounds, control escapes, surrogates, noncharacters,
ordering and duplicate names.

`RfcExamples.lean` exhibits an RFC 8259 text containing a wide exponent and
an unpaired escape. It also shows that the mandatory RFC 7493 rules reject
the unpaired escape inside a container and reject duplicate names with
different escape spellings.

`Runtime.literal_spec` characterizes the translated literal reader's success
and error results. `scan_string_iff` characterizes successful translated
string scans by their decoded body and byte budget. `scan_string_name` derives
the scalar sequence from a successful scan, and `translated_quoted_names`
connects translated comparison to scalar equality and order.
`Runtime.canonical_predecessor_iff` connects that order to the translated
insertion check. `append_ordered_name` lifts the last-name comparison to the
ordered prefix of the object. `Runtime.document_node_bound` bounds the node
count of each successful translated decode. `Runtime.copy_exact` proves the
translated writer's bounded span copy.

`scan_mantissa_spec` gives the exact integer and fraction boundaries and
the first and last nonzero digit offsets. `scan_exponent_spec` reads the
optional exponent and gives its capped signed magnitude and spelling.
`MantissaScanResult.significant_digits` derives a finite significant-digit
run from a successful nonzero mantissa. `check_range_refines` connects
the translated binary64 range check to octet comparison against the
boundary significands.
`Runtime.document_step_bound` bounds the translated outer parser's successful
continuations by the source length. Its rank is unread source bytes.
`Runtime.decode_total` proves that either translated mode returns for every
input and configuration. `Runtime.decode_loop_attempt_bound` includes the
last finish or refusal attempt.

`Runtime.link_refines` specifies the translated updates to the parent,
child and predecessor rows when splicing an indexed child. Given an ordered
chain of occupied member slots, `Runtime.child_cannot_add_duplicate` rules out
a successful insertion of a name equal after unescaping. For a finite
member chain, `Runtime.insert_before_scan_work_bound` bounds the logical
comparison rounds of the translated fallback search by the node capacity
times one plus the decoded string byte limit. `Runtime.document_members`
establishes the chain premises throughout a successful translated parse.
`Runtime.document_object_names_distinct` proves that every occupied object
in either decoder's result has a finite chain with distinct decoded names
and a member count within the configured limit.
`Runtime.document_array_children_ordered` establishes finite occupied array
chains in allocation order. `Runtime.document_name_work_bound` charges the
last-name check and the fallback comparisons along successful traces.
`Runtime.document_refusal_name_work_bound` covers those comparisons up to and
including a terminal refusal. Initialization refusals require no member-name
comparisons.

`scan_canonical_number_span` and `scan_general_number_span` connect exact
translated number spans to the independent lexical functions.
`scan_canonical_number_ready` and `scan_general_number_ready` prove the
converse for complete number lexemes at a number boundary. The translated
scanner consumes the lexeme and records the same exact decimal.
`parse_string_source_tokens` proves that a translated string scan consumes
the same UTF-8 prefix and gives the same scalar sequence as the independent
string reader. `parse_string_ready` proves the converse under the configured
decoded-byte budget and the I-JSON scalar rules. The proofs cover arbitrary
mixtures of literal UTF-8, short escapes, BMP escapes and surrogate pairs.
`Runtime.decode_canonical_number_root`, `Runtime.decode_canonical_string_root`,
`Runtime.decode_canonical_literal_root` and `Runtime.decode_general_number_root`
lift the independent lexical reads to public decoders for complete, bounded
scalar inputs. Each returns a one-slot document with the same semantic value.

`Runtime.decoded_value_unique` interprets each returned index as exactly
one semantic tree. `Runtime.canonical_decoder_unambiguous` gives equality
of semantic interpretations of the same accepted canonical wire and
configuration. `Runtime.document_token_grammar` derives the structural grammar
from a complete translated parse trace. `Runtime.canonical_decode_wire_grammar`
and `Runtime.general_decode_wire_grammar` also prove that the independent UTF-8
decoder and lexer read those exact source-order tokens from the input bytes.
`Runtime.canonical_decode_wire_unambiguous` gives a unique independent wire
value for a successful canonical input. `Runtime.indexed_root_within` proves
the recursive depth, string, member and distinct-node budgets for the indexed
value returned by either mode. `Runtime.DocumentTokens.indexed_value` connects
the complete wire value to the returned index, up to recursive object
permutations in general mode. `Runtime.canonical_decode_accepts` and
`Runtime.general_decode_accepts` prove that successful public decodes satisfy
the independent bounded profile. `Runtime.canonical_acceptance_unambiguous`
proves agreement between independent acceptance and the returned indexed value.
`Runtime.canonical_decode_complete` and `Runtime.general_decode_complete`
prove the converse for all independently accepted bounded documents.
`Runtime.acceptance_source` recovers the original UTF-8 lexemes and the
recursive budgets.
`Runtime.parse_value_prefix_ready` verifies the translated parser on each
independent value opener. `Runtime.child_ready` and
`Runtime.decode_trace_ready` build a successful machine insertion and replay
a complete trace, respectively. The trace retains the remaining node budget
and the object-name constraints of each open container.

`renderValue` is the independent canonical serializer. It renders strings and
decimals by their semantic values, preserves array order, and sorts members
recursively. `RenderExamples.lean` exercises both general-to-canonical
serialization and canonical idempotence on concrete nested values.
`Runtime.encoder_walk_of_document` certifies finite traversal for every
decoded index. `Runtime.document_opening_origins` supplies the original
source reads for its local opening contracts. `Runtime.encode_decoded_value`
proves the encoder writes the exact recursive `renderValue` bytes of the
indexed tree when the payload fits the configured limit and caller buffer.
It also proves the returned length and preservation of the caller's suffix.
`Runtime.encode_decode_scalar_roundtrip` proves that the public canonical
decoder recovers the same one-slot scalar value from the actual encoder prefix.
`Runtime.encode_decode_roundtrip` extends the result to every finite indexed
document. It preserves the complete value and the caller-buffer suffix when
the canonical bytes fit the original byte limit and the output buffer.

The work proofs account for translated dispatch reads, scalar-reference
string visits, and the translated number digit and endpoint loops on both
success and refusal. The string and number bounds sum consumed source spans
and charge terminal refusals separately. `StringSimd.first_special_probe_bound`
bounds the SIMD string scan by one full-block probe per sixteen available
bytes and one failed load at a short tail. Literal comparisons have a fixed
bound per invocation. The handoff lists the cost measures and their bounds.

`Base64.decode_alphabet_refines` proves each entry of the translated reverse
alphabet. `Base64.decode_buffer_refines` gives the exact status and caller
buffer effects for the translated decoder. When the framing and capacity
checks pass, `Base64.decode_payload_refines` connects it to the independent
RFC decoder. `Base64.encode_payload_refines` connects the translated encoder
to the independent RFC encoder, and `Base64.encode_decode_roundtrip` proves
the recovery of the input octets from the encoded prefix.
