# JSON codec handoff

## Implemented

- `fictionet-proto-json` provides `decode`, `decode_canonical` and
  `Document::encode`. It borrows the caller's bytes and uses a fixed array of
  owned spans and links. The parser and encoder walk nested values without
  recursive Rust calls or per-value allocation. Object traversal follows
  decoded Unicode scalar name order. Both decoders refuse duplicate names.
  The string scanner carries the named `Spelling` enum through its loop and
  returns the accumulated case at the closing quote.
- The base64url encoder and strict unpadded decoder use caller-owned output
  buffers. A full group reads four reverse-alphabet entries and checks them
  together before writing any output for that group. The decoder also checks
  final group size and unused tail bits.
- [SPEC.md](SPEC.md) maps the RFC requirements to the profile. The Lean package
  contains the RFC 8259 grammar and mandatory RFC 7493 rules, the bounded
  canonical interface, a shared structural recognizer, a canonical serializer,
  examples, and proofs over translated operations.
  Charon and Aeneas generated the full crate without opaque declarations.
- Rust verification passed nine crate tests, strict Clippy, rustfmt, Cargo doc
  and a forced Aeneas regeneration check. A differential check ran 4,000
  round trips across 2,000 deterministic JSON values. It compared exact
  decimal meaning and verified that different permitted object orders and
  string spellings produce identical canonical bytes.
- The first commit built with Lean 4.36.0-rc2 and Aeneas
  `0d21a9ec7bbbb110110cacc14464a47fd71c8705`. The continuation uses the pinned
  Aeneas checkout at `6a57732d7c974a91de600b952cc8747c474fccc0` and the lane's
  private Lean library. The old local Lake manifests still named the shared
  Aeneas checkout after sourcing the new environment. Both worktree manifests
  were corrected to name the private library.
- The pinned `lake build --wfail` passed for both the specification and full
  translation. Cargo test, strict Clippy, formatting and Cargo doc also
  passed, as did pinned Aeneas regeneration and the translation check.
- `cargo xtask verify protocols/json/verification/spec` passed. Record
  `proto-json-target/verify-runs/1795021096254938661.json` names this worktree
  and its private Aeneas library for the previous handoff. It reports zero
  translation axioms.
- The continuation passed `cargo test --all-features --all-targets`, strict
  Clippy, `cargo fmt --check`, Cargo doc, Aeneas regeneration and the forced
  translation check. The private `lake build --wfail` runs passed for both
  the full translation and specification.
- The continuation gate record is
  `proto-json-target/verify-runs/1795025251124427395.json`. It names this
  worktree, verified code commit `2b4d453be0`, and the private Aeneas Lean
  library. It reports zero translation axioms and zero theorem axioms.
- This continuation passed all nine Rust tests, all benchmark smoke cases,
  strict Clippy, rustfmt, Cargo doc, pinned Aeneas generation and the forced
  translation check. The specification and translated crate both passed
  `lake build --wfail` with the private Aeneas library. The translated
  crate reported a package-directory manifest warning and completed.
- The latest gate record,
  `proto-json-target/verify-runs/1795028092997000509.json`, names this worktree,
  proof commit `0b027dfc3e` and the private Aeneas library. It reports zero
  translation axioms and zero theorem axioms.
- The proof continuation passed Cargo tests and benchmark smoke cases,
  strict Clippy, rustfmt and Cargo doc, plus forced Aeneas generation and
  its forced check. Both private `lake build --wfail` invocations completed.
  The full translation build reported an out-of-date packages-directory
  manifest warning. The gate `cargo xtask verify protocols/json/verification/spec`
  passed after the recursive encoder proof. Record
  `proto-json-target/verify-runs/1795033720776378317.json` names this worktree,
  verified revision `288ed837fa`, and its private Aeneas library at
  `6a57732d7c974a91de600b952cc8747c474fccc0`. It reports zero translation
  axioms and zero theorem axioms. The record includes Cargo's generated
  root lockfile change, which was cleaned from the worktree after verification.

- The lexical and scalar-root continuation passed Cargo tests and benchmark
  smoke cases, strict Clippy, formatting, Cargo doc, forced Aeneas generation
  and the forced translation check. Both private `lake build --wfail` builds
  completed. The translated package retained the packages-directory manifest
  warning. The gate record
  `proto-json-target/verify-runs/1795037180706156288.json` names this worktree,
  verified revision `004086219a`, and the private Aeneas Lean library at
  `6a57732d7c974a91de600b952cc8747c474fccc0`. It reports zero translation
  axioms and zero theorem axioms. Cargo's generated root lockfile change in
  the gate record was cleaned after the run.
- The wire-grammar continuation passed all nine Rust tests and benchmark
  smoke cases, strict Clippy, formatting, Cargo doc, and pinned forced Aeneas
  regeneration and check. The translated package passed the private
  `lake build --wfail` with the existing packages-directory manifest warning.
  The Rust check log is `proto-json-target/checks-canonical-trace.log`.
  The full private specification build passed 3,962 jobs. The gate record
  `proto-json-target/verify-runs/1795040721645032389.json` names this worktree,
  verified proof revision `8a0dc5036d`, and its private Aeneas Lean library
  at `6a57732d7c974a91de600b952cc8747c474fccc0`. It reports zero translation
  axioms and zero theorem axioms. Cargo refreshed the root lockfile during the
  checks. That generated change was removed after the gate.
- The recursive wire-to-index proof passed both private Lean builds, Cargo
  tests and benchmark smoke cases, Clippy, formatting, Cargo doc and forced
  Aeneas regeneration and check. Gate record
  `proto-json-target/verify-runs/1795043541252195745.json` identifies
  `cf729801b7`, this worktree and the private Aeneas library. It reports zero
  translation and theorem axioms. Cargo refreshed the root lockfile during the
  gate.
- The scalar-completeness and parser-readiness checkpoint passed private
  Lean builds, Cargo tests and benchmark smoke cases, Clippy, rustfmt, Cargo
  doc and forced Aeneas regeneration and check. Gate record
  `proto-json-target/verify-runs/1795045025534378309.json` identifies
  `e54bf25d1e`, this worktree and the private library. The gate reports zero
  translation and theorem axioms.
- The complete grammar and scanner accounting checkpoint passed all nine
  Rust tests and benchmark smoke cases, strict Clippy, rustfmt, Cargo doc,
  forced Aeneas generation and the forced translation check. The private
  specification build completed 4,014 jobs. The private translation build
  completed 3,747 jobs with the existing packages-directory manifest warning.
  Gate record `proto-json-target/verify-runs/1795046567470587736.json` names
  this worktree, proof revision `52ab7ba284` and the private Aeneas library
  at `6a57732d7c974a91de600b952cc8747c474fccc0`. It reports zero translation
  and theorem axioms. The generated root lockfile update was removed after
  verification.

## Theorems

| Theorem | Statement |
| --- | --- |
| `reads_unique`, `document_unique`, `accepts_unique`, `canonical_unique` | A grammar production has a unique result and suffix. A complete token sequence and a bounded accepted byte sequence each have one semantic value under the specified grammar. |
| `ordered_names_distinct`, `canonical_object_names_distinct`, `canonical_object_names_ordered` | Strict scalar ordering implies distinct names. Every canonically accepted root object has distinct decoded names in that order. `Fits` requires the object rule recursively. |
| `ordered_names_unique`, `equivalent_canonical_object_order` | Strictly sorted permutations have identical name order, including the names of two semantically equivalent canonical objects. |
| `Rfc.ijson_is_json`, `Rfc.ijson_names_distinct`, `generalNumber_refines_rfc` | An RFC 7493 text is an RFC 8259 text. Every RFC 7493 object has distinct names after unescaping. An accepted general-interface number has the same decimal meaning under the RFC grammar. |
| `accepts_refines_ijson`, `document_refines_ijson`, `generalTokens_refines_rfc`, `canonicalTokens_refines_rfc`, `canonicalNumber_refines_rfc` | In either mode, a bounded accepted document satisfies mandatory I-JSON rules on the same bytes. The bridge preserves exact decimals, decoded strings and member names, and source order. |
| `within_array_bound`, `within_object_bounds` | Every container child charges a node. A root container's children leave room for the root, and object membership respects its configured cap. |
| `Runtime.decode_node_bound`, `Runtime.document_node_bound`, `Runtime.step_node_progress` | A successful translated decode in either mode occupies between one slot and the configured node capacity. A successful step keeps the node count or adds one within capacity. |
| `Runtime.child_prefix_at_member_limit`, `Runtime.container_at_depth_limit`, `Runtime.close_progress` | Creating a child or opening a container at its configured limit is refused. Closing a container advances the byte position by one and preserves the node count. |
| `Runtime.copy_exact` | The translated writer's span copy terminates for in-bounds input and output, copies exactly the requested bytes, advances by the span length, and preserves the output outside that range. |
| `reads_work`, `reads_progress` | A structural derivation consumes a nonempty token prefix, with at most twice its length minus one production firings. |
| `recognize_complete`, `readDocument_iff`, `readDocument_refuses` | Sufficient fuel finds every grammar derivation. The total token recognizer accepts exactly complete structural documents and rejects precisely when there is no complete derivation. |
| `Base64.decode_encode`, `Base64.decode_sound`, `Base64.encode_length`, `Base64.decode_length` | The independent base64url codec round-trips in both directions, validates octet range, and has exact size formulas. |
| `Base64.sextet_refines`, `Base64.alphabet_refines`, `Base64.decode_alphabet_refines` | The translated encoding alphabet and both decoding lookups agree with the RFC. The reverse table contains the invalid sentinel for every other octet. |
| `Base64.decode_buffer_refines`, `Base64.decode_payload_refines` | The translated decoder is total and has the exact return status and buffer effects. With valid framing and enough capacity, success agrees with the independent decoder and writes its exact payload. |
| `Base64.encode_groups_loop_refines`, `Base64.encode_full_groups_payload`, `Base64.encode_buffer_refines`, `Base64.encode_payload_refines` | The translated full groups and both tails write exactly the independent RFC encoding. The public encoder returns the exact length or refuses capacity without writing. |
| `Base64.encode_decode_roundtrip` | Decoding the translated encoder's returned prefix in sufficiently sized buffers recovers every input octet and preserves the recovery buffer beyond the payload. |
| `Base64.decode_invalid_length`, `Base64.decode_output_too_small`, `Base64.encode_output_too_small`, `Base64.decode_two_symbol_tail_rejects` | The translated checks refuse those cases without changing the output. The tail theorem assumes exactly two remaining alphabet symbols and nonzero unused bits. |
| `lexerByteInBounds`, `lexerByteOutOfBounds`, `lexerDecimalDigit`, `lexerScalarAccepted`, `lexerScalarInteroperable`, `lexerUtf8Width` | The translated lexer has the specified read, digit, Unicode scalar validity, interoperability, and UTF-8 width behavior. |
| `lexerExponentInRange`, `lexerExponentOutOfRange`, `lexerExponentDigit`, `lexerBinary64MinDigits`, `lexerBinary64MaxDigits` | Translated exponent checks accept the interior and reject the exterior, checked decimal accumulation agrees with the arithmetic, and the threshold digit arrays equal the exact binary64 endpoints. |
| `exponent_digits_loop_spec`, `exponent_cutoff_agrees` | The translated exponent loop consumes the consecutive digits and computes their capped fold. The cap preserves exact arithmetic until crossing it, and a capped and exact exponent both remain outside the binary64 envelope after a bounded adjustment. |
| `lexerStringClosingQuote`, `lexerStringMissingClosingQuote` | The translated string loop consumes a closing quote with the accumulated spelling or reports syntax at end of input. |
| `scalar_at_progress`, `scan_string_spec`, `scan_string_iff`, `StringBody.unique`, `StringBody.work` | Translated scalar and string reads terminate. A complete body fits the source and decoded-byte bounds and has one scalar sequence, byte size, end, and spelling. Each body transition consumes at least one source byte. |
| `scan_string_name`, `parse_canonical_string_iff` | Successful scans produce the interoperable characters used by translated name comparison. The parser's canonical string entry point requires the body to have canonical spelling. |
| `Runtime.parser_byte_spec`, `Runtime.skip_spec` | The translated byte read returns the indexed byte or the zero sentinel. Skipping terminates at the first non-whitespace byte, advances at most the remaining source length, and refuses whitespace in canonical mode. |
| `Runtime.push_full`, `Runtime.push_room`, `Runtime.put_room`, `Runtime.decode_input_limit`, `Runtime.canonical_source`, `Runtime.indexed_storage_length` | The translated index and writer enforce their local capacity contracts. The canonical decoder preserves input and limits on success. Node storage has the fixed configured length. |
| `Runtime.finish_requires_end`, `Runtime.duplicate_at_last_member` | The translated finish stage checks complete consumption. A new name that the translated comparator reports equal to the object's last name is refused. |
| `compareNames`, `translated_names_equal`, `translated_names_before`, `translated_quoted_names` | Given scalar decoder derivations for both names, the translated comparator terminates and compares their decoded Unicode scalar sequences. Its equality and strict ordering agree with the interface definitions. |
| `Runtime.canonical_predecessor_iff`, `append_ordered_name` | With a decoded last name and candidate, the translated predecessor check accepts the last node as predecessor exactly when its name precedes the candidate's. Appending that candidate preserves pairwise order and hence distinctness for an already ordered prefix. |
| `Runtime.insert_before_loop_refines`, `Runtime.insert_before_rejects_duplicate` | The translated fallback search terminates on a finite child chain and takes the same branches as scalar-order search. Given an ordered chain, it refuses any existing name, including a duplicate before the last member. |
| `Runtime.literal_spec` | The translated literal reader at an in-bounds start terminates. Success is exactly an in-bounds byte-for-byte match and returns the next position. Failure is a syntax refusal. |
| `scan_digits_spec`, `scan_mantissa_spec`, `MantissaScanResult.progress` | The translated mantissa consumes the RFC integer and optional fraction runs, records the exact first and last nonzero offsets, and refuses a missing run. A successful mantissa advances and stays inside the source. |
| `exponent_digits_spec`, `scan_exponent_spec`, `ExponentResult.end_bound` | The translated exponent reads the optional marker and sign and the required digit run, records the capped signed value, and distinguishes canonical spelling. An absent exponent contributes zero without consuming input. |
| `SignificandDigits.of_span`, `MantissaScanResult.significant_digits`, `compare_significands_refines`, `check_range_refines` | A successful nonzero mantissa supplies a finite significant-octet run that skips the point. The translated range check compares that run lexicographically with the relevant binary64 endpoint array and refuses exponents outside the envelope. |
| `scan_number_progress`, `Runtime.string_progress`, `Runtime.value_progress` | Successful translated reads consume a nonempty span within the source. The string proof includes the quoted-body derivation and spelling. The value proof characterizes the fields of the fresh node. |
| `Runtime.MemberChain.lookup`, `Runtime.child_predecessor_rejects_duplicate` | In an ordered linked member chain with a recorded last member, any candidate equal after unescaping to a stored name is refused. General mode returns `DuplicateName`. Canonical mode returns `DuplicateName` for a repeat of the last name and `NonCanonical` for a repeat of an earlier name. |
| `Runtime.child_stages`, `Runtime.decode_initial_stages`, `Runtime.document_parse_result` | A successful child step exposes its prefix and value reads, reservation, predecessor search, link and cursor transition. The decoder exposes the root installation before starting the loop and returns the original source, configuration and parsed index. |
| `Runtime.step_position_progress`, `Runtime.ParserSteps.bounded`, `Runtime.step_well_founded`, `Runtime.decode_loop_trace`, `Runtime.document_step_bound` | Each successful outer step consumes input. The number of consecutive successful steps is bounded by unread bytes, so there is no infinite chain of such steps. A returning loop has a finite trace ending in a finish or refusal. A successfully decoded document has strictly fewer outer steps than input bytes. |
| `NameScalars.unique`, `Runtime.MemberChain.unique`, `Runtime.MemberChain.distinct_slots`, `Runtime.MemberChain.capacity_bound` | A name body has one decoded scalar sequence and an indexed member link has one finite name chain. A finite chain never repeats a slot and has length at most the configured node capacity. |
| `Runtime.link_refines`, `Runtime.MemberChain.after_push`, `Runtime.child_cannot_add_duplicate` | The translated splice changes the specified first, last, next and count fields. Reserving a slot preserves the chain of occupied names. A successful translated child step cannot commit a duplicate under those chain premises. |
| `nameComparisonRounds_bound`, `Runtime.insert_before_loop_work_bound`, `Runtime.insert_before_scan_work_bound` | The logical scalar comparison cost follows the translated search order. A scan of a candidate with a configured byte budget gives a total fallback comparison bound of node capacity times one plus that budget. |
| `Runtime.memberSearch_split`, `Runtime.child_predecessor_split`, `Runtime.ordered_member_insertion` | A successful predecessor lookup chooses the end of a prefix whose names precede the candidate. Every remaining name follows the candidate. Canonical insertion puts the candidate at the end. |
| `Runtime.link_reads`, `Runtime.MemberChain.splice`, `Runtime.ObjectMembers.after_link` | The translated splice changes exactly the parent, child and optional predecessor rows. Applied at the selected position, it preserves the finite, ordered chain of occupied children, last slot and member count. |
| `Runtime.step_members`, `Runtime.document_members`, `Runtime.document_object_names_distinct` | The outer translated parser preserves the member invariant from root installation onward. Every occupied object of a returned document has distinct decoded member names, and its linked chain length equals its recorded member count and stays within the configured limit. |
| `Runtime.SiblingChain.append`, `Runtime.document_array_children_ordered`, `Runtime.IndexMembers.children`, `Runtime.IndexMembers.root_links` | An array append preserves allocation order. Every occupied row has a finite child chain whose slots were allocated after their parent. The root has both parent and sibling sentinels. |
| `Runtime.scan_number_total`, `Runtime.value_total`, `Runtime.child_prefix_total`, `Runtime.step_total`, `Runtime.decode_total` | The public translated decoder returns a Rust document or Rust error for every input, mode and configuration. On reachable cursors, depth arithmetic and array accesses are defined. |
| `Runtime.decode_loop_attempt_bound`, `Runtime.child_predecessor_cost`, `Runtime.document_name_work_bound` | An outer run takes at most one continuation per unread source byte and one final attempt. Counted member-name comparisons on a successful document are bounded by the input size times `(min(node slots, member limit) + 1) * (string-byte limit + 1)`. |
| `binary64RangeOctets_interoperable`, `finish_nonzero_interoperable`, `scan_number_decimal` | Significant octets and the signed adjusted exponent denote an exact decimal. The translated magnitude check agrees with the independent rational binary64 envelope, and the clipped exponent cannot alter an accepted value. |
| `scan_canonical_number_span`, `scan_general_number_span` | On the exact consumed interval, a successful translated number scan agrees with the independent general number lexer. A scan marked canonical also agrees with the canonical lexer. Both preserve exact zero or the normalized signed coefficient and scale. |
| `scan_scientific_number_ready`, `scan_canonical_number_ready` | Any complete canonical lexeme accepted by the independent number lexer is accepted by the translated scanner at a number boundary. The translated endpoint and normalized decimal agree with the independent read. |
| `StringBody.source_chunks`, `parse_string_source_tokens`, `string_read_chunks`, `parse_string_ready` | The translated and independent readers agree on the wire prefix, decoded scalars and ending in either mode. The converse assumes interoperable scalars and the configured decoded-byte budget. |
| `Runtime.decode_scalar_root`, `Runtime.decode_canonical_number_root`, `Runtime.decode_canonical_string_root` | A complete scalar scan occupies one public decoder slot. A complete canonical number or string, accepted by the independent reader and within the configured limits, decodes to the same scalar value through the public canonical decoder. |
| `StringBody.decoded_bytes`, `parse_general_string_iff`, `parse_string_fits`, `parse_ascii_string_with_escapes_iff` | The two translated parser modes enforce the same decoded UTF-8 byte budget as the interface. Arbitrary mixtures of literal ASCII and short escapes agree with the independent tokenizer and its mode and budget rules. |
| `hex_quad_refines`, `parse_unicode_unit_string`, `canonical_unicode_unit_refuses` | A translated hexadecimal quad returns the independent lexical code unit or a syntax error. A quoted interoperable BMP escape consumes eight bytes and agrees with the independent token in the allowed mode. The canonical tokenizer rejects alternate escape spellings. |
| `Runtime.scalar_at_utf8_literal`, `Runtime.scalar_at_utf8_decoded`, `Runtime.scalar_at_raw_source`, `Runtime.scalar_at_raw_decodes` | Independent multibyte UTF-8 decoding determines the translated read and its exact endpoint. Each successful raw translated scalar read consumes its exact independent UTF-8 encoding and yields the same character. |
| `Runtime.emit_scanned_decimal`, `Runtime.emit_scanned_string_render` | The translated emitters produce the independent renderer's exact number or quoted-string bytes from a successful scan, within the writer and output bounds. |
| `Runtime.encoder_walk_of_document`, `Runtime.encode_decoded_document` | Every successfully decoded index supplies a finite encoder walk. With local openings and capacity for the resulting payload, the translated public encoder writes that payload, returns its length and preserves the suffix. |
| `Runtime.encode_decoded_number_root`, `Runtime.encode_decoded_string_root`, `Runtime.encode_decoded_literal_root`, `Runtime.encode_empty_container_root` | Decoded scalar roots emit the independent canonical renderer's bytes. A childless indexed array or object emits its two delimiters. |
| `parse_literal_utf8_string`, `StringBody.literal_tokens_source`, `scalar_at_surrogate_refines`, `parse_chunked_string` | Literal UTF-8 bodies agree with the independent tokenizer in both directions. Valid interoperable surrogate pairs yield the independent supplementary scalar and alternate spelling. Certified mixtures of UTF-8 literals and short escapes agree in both permitted modes. |
| `scan_omitted_exponent_ready`, `scan_written_exponent_ready`, `scan_canonical_mantissa_ready`, `scan_canonical_zero_ready` | The translated scanner consumes and interprets the indicated canonical number components at their exact boundaries. The zero theorem runs the entire number reader when the next byte cannot extend zero. |
| `Runtime.document_opening_origins`, `Runtime.NamePlacement`, `Runtime.encode_decoded_document_openings` | Every returned row retains its original input read. Scalar spans and their childless shape are preserved. Exactly object children have name spans. The encoder's local openings are derived from those reads on every accepted document. |
| `Runtime.decoded_value_unique`, `Runtime.canonical_decoder_unambiguous` | Each returned index has precisely one finite semantic tree of exact decimals, decoded strings, and ordered descendants. Two interpretations of one successful canonical input under the same configuration give the same tree. |
| `render_object_ordered`, `Runtime.NodeOpening.scalar_agrees`, `Runtime.encode_decoded_value` | The independent renderer retains the already sorted order of object members. The translated encoder writes its exact full recursive rendering for the unique indexed value when the output fits both limits, and preserves the caller-buffer suffix. |
| `scan_general_number_ready`, `Runtime.decode_general_number_root` | A complete general lexeme at a number boundary yields the same exact decimal in the translated scanner. A whole-input lexeme within the configured budgets decodes to that decimal in one occupied slot. |
| `Runtime.decode_canonical_literal_root`, `render_string_readable`, `render_scanned_number_readable`, `Runtime.encode_decode_scalar_roundtrip` | Null and both Boolean literals reach the public decoder. The canonical string and number readers accept rendered scalar payloads. For either source mode, canonical decoding of the actual encoder prefix recovers the same scalar, and encoding preserves the output suffix. |
| `Runtime.child_prefix_stages`, `Runtime.document_token_grammar`, `Runtime.DocumentTokens.canonical_words`, `Runtime.DocumentTokens.general_words` | The translated read positions account for each punctuation byte, name, value opener and whitespace interval. The complete execution produces a structural derivation and an exact partition of the source into independent lexeme spellings in both modes. |
| `canonical_tokens_of_words`, `general_tokens_of_words`, `Runtime.canonical_decode_wire_grammar`, `Runtime.general_decode_wire_grammar` | Independent lexers recover the observed source-order tokens. Every successful translated document has valid UTF-8 and a complete independent lexical and structural derivation on the original bytes. |
| `Runtime.canonical_decode_wire_unambiguous`, `Runtime.canonical_decode_rfc_text`, `Runtime.general_decode_rfc_text` | All independent canonical derivations for a successfully decoded canonical wire have one source-order value. Both successful modes refine RFC 8259 JSON text on the same bytes. |
| `Runtime.child_refusal_name_work`, `Runtime.step_refusal_name_work`, `Runtime.document_refusal_name_work_bound` | Terminal comparison work follows the actual predecessor lookup. Including continuations, a refused input requires at most `(input bytes + 1) * (min(node slots, member limit) + 1) * (string-byte limit + 1)` scalar comparison rounds. |
| `Runtime.document_index_depth`, `Runtime.indexed_root_fits`, `Runtime.indexed_root_within` | Each returned container's actual ancestry stays inside the configured depth. Every indexed value satisfies the bounded profile, including decoded name and string budgets, member count and sorted names. Disjoint sibling footprints bound the recursive node count by the fixed capacity. |
| `Runtime.DocumentTokens.scalar_value` | For either mode, a scalar meaning of the actual input token trace equals the value in the returned root slot. |
| `Runtime.ChildInsertion.lists`, `Runtime.ChildList.agrees`, `Runtime.DocumentTokens.indexed_value` | A translated insertion appends in wire order for arrays and canonical objects. A general object insertion may permute children. The complete trace recovers the wire value from the returned index with exactly those recursive order rules. |
| `Runtime.canonical_decode_accepts`, `Runtime.general_decode_accepts`, `Runtime.canonical_acceptance_unambiguous` | Successful public decodes satisfy the full independent bounded profile. Any acceptance of the same canonical bytes under the profile gives the same value as any interpretation of the returned canonical index. |
| `canonical_tokens_source`, `general_tokens_source`, `Runtime.acceptance_source` | Independent acceptance supplies exact source lexemes with decoded scalars, number boundaries, whitespace and recursive resource budgets. |
| `Runtime.lexed_next_ready`, `Runtime.lexed_end_ready`, `Runtime.delimiter_ready`, `Runtime.parse_value_prefix_ready` | Translated skips, delimiters and every valid value opener advance to the same unread UTF-8 suffix. String and container readiness require their local bounds. |
| `Runtime.child_predecessor_ready`, `Runtime.child_ready`, `Runtime.step_child_ready`, `Runtime.step_comma_ready`, `Runtime.step_close_ready`, `Runtime.decode_trace_ready` | A fresh decoded name with the required order selects a predecessor. With capacity, a valid child step occupies exactly one new slot. Delimiter steps advance to the next phase or enclosing container. A finite complete translated trace returns the corresponding index through the public decoder. |
| `Runtime.scalar_acceptance_complete` | Every independently accepted bounded scalar decodes in the selected mode to one occupied slot with the exact specified value. This includes permitted surrounding whitespace in general mode. |
| `Runtime.decode_acceptance_complete`, `Runtime.canonical_decode_complete`, `Runtime.general_decode_complete` | Any independent bounded acceptance yields a finite successful translated run. Its index gives the same value in canonical mode and a recursively equivalent value in general mode. The trace is built by decreasing unread token count while preserving the remaining capacity and member-name constraints. |
| `Runtime.canonical_decode_iff`, `Runtime.general_decode_iff`, `Runtime.decode_refines_ijson` | Public success agrees exactly with bounded acceptance in each profile. Successful decoding of the original bytes satisfies mandatory I-JSON requirements. |
| `canonical_render_document`, `Runtime.indexed_root_renderable_decimals`, `Runtime.rendered_document_accepts`, `Runtime.encode_decode_roundtrip` | The canonical grammar reads the rendering of every indexed value, with exact decimals. If the bytes fit, the translated encoder writes the canonical rendering, preserves the buffer suffix and canonical decoding of the returned prefix recovers that same complete value. |
| `Runtime.decode_dispatch_reads_bound`, `Runtime.decode_loop_child_prefix_reads_bound` | On either result, the initial skip, outer skips and dispatch, and final attempt take at most `2N + 2` byte-reader calls. Interior object-prefix skips and colon reads in the loop take at most the unread length plus two, including the last refusal. |
| `Runtime.scan_string_trace`, `Runtime.StringScanTrace.work`, `Runtime.document_string_work`, `Runtime.document_refusal_string_work` | The translated quoted-string result agrees with a scalar trace that tracks opening, scalar and terminal visits. Across the full document those visits total at most `N` on success and `N + 2*(S+2)` on refusal, with `S` the decoded string limit. |
| `scan_number_work`, `scan_number_success_work`, `Runtime.document_number_work`, `Runtime.document_refusal_number_work` | The translated number loops count integer, fraction, exponent and endpoint comparison visits and their reads. Across full inputs, success takes at most `8N` visits and `10N` reads. Refusal takes at most `12N+4` visits and `15N` reads. |
| `Runtime.literal_work_spec`, `Runtime.value_end_literal_work` | Translated literal reads compare at most five input/reference octet pairs per value, including a terminal mismatch. Input truncation before the loop uses zero comparisons. |

`N` is the input length in bytes. These bounds account for work at the
listed call sites. Numeric byte-read counts include reference bytes for
endpoint comparisons and leave up to seven fixed scanner-wrapper probes
per number outside the count. String counts are scanner dispatch attempts.
UTF-8 continuation and hexadecimal reads inside a scalar attempt remain
separate from that dispatch count. The implementation bounds those reads
by the UTF-8 width and the four-hex-digit escape width.

The independent spec examples cover a nested canonical object, escaped and
literal Unicode, disallowed scalar values, duplicate names, exponent
boundaries, canonical and alternate spellings, and syntax rejection. The
serializer examples exercise string escapes, actual scalar order across
planes, and parse/render idempotence for a nested example. Base64url examples
include RFC 7515 Appendix C's `A-z_4ME`, the empty string and refusals for
padding, whitespace, one-symbol tails and nonzero unused bits.
The RFC examples exercise `1e400` and an unpaired escape allowed by the JSON
grammar, surrogate pairing, and equality of escaped and literal spellings of
one member name. The I-JSON rule refuses those duplicate names. The bounded
examples include `9.007199254740993e15`, whose exact value is proven in Lean.
`TranslatedExamples.lean` proves that the translated literal reader consumes
`null` and returns position four, refuses truncated `nul`, and consumes a
canonical short escape within a one-byte decoded budget.
It also checks a mixed string that decodes to `é`, newline, `A` and `😀`
from raw UTF-8, a short escape, a BMP escape and a surrogate pair. The
translated parser leaves the following comma unread.
The public canonical decoder accepts the complete short-escape newline
token as one indexed string row.
`Base64TranslatedExamples.lean` proves that the translated decoder returns
the five expected bytes for `A-z_4ME` and preserves the extra output byte.
`NumberTranslatedExamples.lean` checks the mantissa bounds and significant
digit offsets of `10.020e-03`, its alternate-spelling exponent of minus three,
and rejection of `1.` by the translated mantissa reader. The translated range
check accepts the significant digits and adjusted exponent of `1e308` and
refuses those of `2e308`. It also checks that the complete translated scanner
consumes `-1.25e-3` as `-125 × 10⁻⁵` before a closing bracket.
`DocumentTranslatedExamples.lean` proves that the public translated canonical
decoder accepts `[]` with exactly one occupied row and full root span,
that its indexed value is the empty array and the exact encoder payload is
`[]`, and that the same decoder refuses `[` with `Syntax`. Its source trace
contains exactly the opening and closing bracket tokens. The independent
bounded profile and the translated index both give the empty array value.
The same module proves that the general decoder accepts `\tnull\r` and
stores the null value in exactly one occupied slot.
`NestedTranslatedExamples.lean` proves that canonical `{"a":[null]}`
decodes with a two-container depth limit, one-member limit, a one-byte
decoded string limit and three slots. Re-encoding writes 12 bytes into a
13-byte buffer, preserves the following byte, and canonical decoding
recovers the same indexed document.
`GeneralNumberRootExamples.lean` proves that the public general decoder reads
`-12.50E+01` as exact −125 and `-0.000E+999` as zero, each in one occupied slot.

## Profile decisions

- RFC 8259 §§6 and 9 permit implementation range and precision limits.
  RFC 7493 §2.2 advises binary64 interoperability. The profile bounds exact
  nonzero magnitudes by the smallest positive subnormal and largest finite
  binary64, inclusive. It preserves decimal precision and maps signed zero to
  zero.
- Canonical acceptance gives one exact decimal meaning under this interface.
  Generic RFC parsers can differ in precision. The accepted canonical token
  `9.007199254740993e15` represents `9007199254740993` here and rounds to
  `9007199254740992` under binary64 round-to-nearest. RFC 7493 §2.2 and
  RFC 8259 §6 permit this difference in parser capabilities. AAuth consumers
  need a shared interpretation for numeric claims.
- RFC 8259 §8.1 permits a parser to ignore a leading BOM. The decoder refuses
  it. RFC 7493 §2.1 forbids noncharacters and surrogates in object names and
  strings in arrays and objects. The decoder applies the same scalar rules to
  a root string.
- RFC 7493 §2.3 specifies post-unescape equality. The profile also requires
  scalar key order, a minimal string spelling and normalized decimal spelling
  in canonical mode. RFC 8785 §3.2 supplies the string escape choices. Its
  UTF-16 sorting and ECMAScript number formatting differ from this profile.
- RFC 4648 §3.5 permits the decoder to refuse nonzero unused bits. This
  implementation requires that refusal alongside RFC 7515 §2's unpadded
  alphabet.

## Benchmark

Divan medians on a Ryzen 9 9900X, pinned to logical CPU 23 with a 100-sample
minimum and 0.1-second minimum. Other lanes were active on the machine. JSON
uses the 70-byte canonical object, its 82-byte alternate form and a 1,024-byte
array of approval records. The 1,024-byte Fictionet run uses 100 node slots.
`serde_json` 1.0.154 builds a `Value`. `simd-json` 0.19.0 builds a
`BorrowedValue` with reusable parsing buffers and a fresh mutable input
prepared outside the timed parse. These return different value representations.
Divan reported no allocations for the Fictionet calls. The pinned bench-support
exposes `Bench::run` and has no `Bench::steady_state` method.

| JSON input | Fictionet general | Fictionet canonical | serde_json | simd-json |
| ---: | ---: | ---: | ---: | ---: |
| 70 B | 305.4 ns | 292.7 ns | 264.9 ns | 196.5 ns |
| 82 B | 327.9 ns | — | 293.5 ns | 209.0 ns |
| 1,024 B | 3.776 µs | 3.927 µs | 4.193 µs | 2.341 µs |

Canonical JSON encode for the 70-byte output took 96.78 ns. Base64url
uses the same JSON documents as raw bytes and an additional 32-byte input.
Both libraries write to caller-owned buffers. The reference is `base64`
0.23.1 with `URL_SAFE_NO_PAD`.

| Raw bytes | Fictionet encode | Base64 encode | Fictionet decode | Base64 decode |
| ---: | ---: | ---: | ---: | ---: |
| 32 B | 26.64 ns | 20.39 ns | 49.72 ns | 25.71 ns |
| 70 B | 49.19 ns | 35.10 ns | 57.66 ns | 42.63 ns |
| 82 B | 53.88 ns | 36.97 ns | 63.60 ns | 44.78 ns |
| 1,024 B | 590.7 ns | 302.7 ns | 701.2 ns | 433.2 ns |

On the same 1,024-byte fixture the prior decoder took 791.7 ns and 20,711
instructions per call. The first table run took 671.2 ns and 17,851
instructions. The final run measured 701.2 ns with the same instruction
count. Optimized assembly shows scalar lookup loops on x86-64 and aarch64.
Both artifacts were generated on Linux. Logs and assembly are under
`proto-json-target` as `bench-comparison-baseline.log`, `bench-comparison-table.log`,
`bench-comparison-final.log`, `json-codec-x86_64.s` and `json-codec-aarch64.s`.
The x86-64 artifact used the pinned Rust 1.99.0. The installed aarch64 Linux
target used Rust 1.99.1.

The rerun used the same release executable, CPU and Divan settings.
Median results are below. Divan again reported zero allocations for the
Fictionet workloads. The 1,024-byte Base64url decoder again took 17,851
instructions. Canonical JSON encode of the 70-byte document took 104.9 ns.
The raw log is `proto-json-target/bench-comparison-continuation.log`.

| JSON input | Fictionet general | Fictionet canonical | serde_json | simd-json |
| ---: | ---: | ---: | ---: | ---: |
| 70 B | 310.4 ns | 305.4 ns | 283.6 ns | 210.7 ns |
| 82 B | 330.4 ns | — | 292.5 ns | 224.3 ns |
| 1,024 B | 3.917 µs | 3.786 µs | 4.424 µs | 2.340 µs |

| Raw bytes | Fictionet encode | Base64 encode | Fictionet decode | Base64 decode |
| ---: | ---: | ---: | ---: | ---: |
| 32 B | 27.43 ns | 20.71 ns | 31.35 ns | 28.21 ns |
| 70 B | 48.57 ns | 34.79 ns | 59.19 ns | 47.63 ns |
| 82 B | 52.94 ns | 35.74 ns | 64.85 ns | 45.13 ns |
| 1,024 B | 591.2 ns | 330.4 ns | 725.7 ns | 407.9 ns |

The proof continuation reran the same release binary, pinned CPU and Divan
settings. Divan again reported zero allocations for the Fictionet cases. Its
1,024-byte Base64url decoder took 17,851 instructions. Canonical JSON encode
of the 70-byte object took 109.7 ns. The raw log is
`proto-json-target/bench-comparison-proof-continuation.log`.

| JSON input | Fictionet general | Fictionet canonical | serde_json | simd-json |
| ---: | ---: | ---: | ---: | ---: |
| 70 B | 290.5 ns | 295.2 ns | 299.3 ns | 189.4 ns |
| 82 B | 330.5 ns | — | 298.2 ns | 210.7 ns |
| 1,024 B | 4.347 µs | 4.217 µs | 4.422 µs | 2.412 µs |

| Raw bytes | Fictionet encode | Base64 encode | Fictionet decode | Base64 decode |
| ---: | ---: | ---: | ---: | ---: |
| 32 B | 29.37 ns | 22.80 ns | 32.35 ns | 26.73 ns |
| 70 B | 52.38 ns | 36.44 ns | 56.79 ns | 42.69 ns |
| 82 B | 56.76 ns | 37.66 ns | 62.41 ns | 47.69 ns |
| 1,024 B | 640.7 ns | 315.5 ns | 670.7 ns | 450.5 ns |

The lexical-proof continuation used the same release executable, CPU and
Divan settings. The 1,024-byte Base64url decoder again took 17,851
instructions. Canonical JSON encode of the 70-byte object took 58.99 ns.
Divan reported zero allocations for the Fictionet cases. The raw log is
`proto-json-target/bench-comparison-string-number-proof.log`.

| JSON input | Fictionet general | Fictionet canonical | serde_json | simd-json |
| ---: | ---: | ---: | ---: | ---: |
| 70 B | 197.6 ns | 197.6 ns | 188.7 ns | 146.9 ns |
| 82 B | 209.0 ns | — | 200.3 ns | 153.2 ns |
| 1,024 B | 2.403 µs | 2.414 µs | 2.823 µs | 1.831 µs |

| Raw bytes | Fictionet encode | Base64 encode | Fictionet decode | Base64 decode |
| ---: | ---: | ---: | ---: | ---: |
| 32 B | 19.85 ns | 14.60 ns | 20.46 ns | 17.96 ns |
| 70 B | 33.62 ns | 22.66 ns | 35.49 ns | 28.29 ns |
| 82 B | 37.37 ns | 24.38 ns | 40.80 ns | 30.33 ns |
| 1,024 B | 393.0 ns | 212.6 ns | 423.0 ns | 262.8 ns |

The wire-grammar continuation repeated the head-to-head comparison on the
same machine. The following JSON medians are from the repeat because the
first 1 KiB canonical result was noisy. Canonical encoding of the 70-byte
document took 59.3 ns. Divan showed zero Fictionet allocations in both runs.

| JSON input | Fictionet general | Fictionet canonical | serde_json | simd-json |
| ---: | ---: | ---: | ---: | ---: |
| 70 B | 198.9 ns | 201.4 ns | 178.1 ns | 150.4 ns |
| 82 B | 208.9 ns | — | 187.5 ns | 155.5 ns |
| 1,024 B | 2.414 µs | 2.423 µs | 2.729 µs | 1.868 µs |

The Base64url table uses first-run medians. The repeat's 1 KiB decode
medians were 726.3 ns and 435.5 ns, with fastest samples of 430.3 ns and
265.3 ns. The first-run fastest samples were 420.5 ns and 262.8 ns. The
instruction counts were 17,851 and 9,890 in both runs.

| Raw bytes | Fictionet encode | Base64 encode | Fictionet decode | Base64 decode |
| ---: | ---: | ---: | ---: | ---: |
| 32 B | 25.47 ns | 15.44 ns | 20.94 ns | 18.43 ns |
| 70 B | 47.71 ns | 23.13 ns | 37.05 ns | 28.77 ns |
| 82 B | 38.61 ns | 24.85 ns | 41.77 ns | 30.65 ns |
| 1,024 B | 398.0 ns | 217.8 ns | 428.3 ns | 267.8 ns |

The four-symbol kernel uses four scalar reverse-table loads per group in
both x86-64 and cross-compiled AArch64 assembly. A native x86-64 LLVM remark
attributes the missed vectorization to early exit and output stores. The
existing scalar kernel retains its verified partial-output behavior. The
repeat logs, both Linux assembly targets and LLVM remarks are under
`proto-json-target/codegen-review`.

The recursive agreement continuation reused the same release executable,
CPU and Divan settings. Canonical encoding of the 70-byte object took
59.61 ns. Divan again measured zero Fictionet allocations. The raw log
is `proto-json-target/bench-comparison-index-acceptance.log`.

| JSON input | Fictionet general | Fictionet canonical | serde_json | simd-json |
| ---: | ---: | ---: | ---: | ---: |
| 70 B | 200.1 ns | 198.9 ns | 178.3 ns | 148.0 ns |
| 82 B | 211.4 ns | — | 192.7 ns | 159.2 ns |
| 1,024 B | 2.443 µs | 2.414 µs | 2.782 µs | 1.939 µs |

| Raw bytes | Fictionet encode | Base64 encode | Fictionet decode | Base64 decode |
| ---: | ---: | ---: | ---: | ---: |
| 32 B | 19.07 ns | 15.07 ns | 21.25 ns | 18.58 ns |
| 70 B | 33.93 ns | 23.75 ns | 36.74 ns | 29.08 ns |
| 82 B | 38.64 ns | 24.85 ns | 42.36 ns | 31.43 ns |
| 1,024 B | 405.5 ns | 216.5 ns | 443.0 ns | 272.8 ns |

## Continuation commits

| Commit | Change |
| --- | --- |
| `bf2bf6e313` | Prove RFC wire refinement, translated node capacity and exact span copying. |
| `13e4a3adee` | Prove translated string scanning and decoded-name agreement. |
| `4561de805a` | Optimize translated base64url group decoding and prove exact decoder refinement. |
| `0b0e7c290e` | Benchmark the same JSON documents and base64url buffers against reference libraries. |
| `9822e97019` | Prove translated base64url encoding and the end-to-end round trip. |
| `7952a28288` | Prove translated whitespace, exponent and member search behavior. |
| `2b4d453be0` | Put the RFC requirements in the Lean modules and check the RFC member-name recommendation. |
| `4c7dd4917c` | Prove mantissa and exponent scanning, outer parser progress, and concrete translated number examples. |
| `2af05d4de3` | Verify member splicing, duplicate refusal under the occupied-chain invariant, and local fallback search bounds. |
| `0b027dfc3e` | Verify the binary64 endpoint comparison against the translated digit arrays and check upper-edge examples. |
| `aa4c372808` | Prove reachable object order, decoded-name uniqueness and configured member limits. |
| `dbbb5cb7b4` | Prove exact decimal magnitude and canonical number span agreement. |
| `b1a78e6d67`, `3ffc5bdfdb` | Prove decoded string sizes, lexical escape families and multibyte UTF-8 reads. |
| `f20327fe3e` | Prove exact scalar emission and the translated encoder's traversal effects. |
| `e8c9f329bf` | Prove public decoder totality and bound member comparison work. |
| `136177d06e` | Prove full array and object child chains and the returned root's links. |
| `79fbb3cf8f` | Recover raw source octets and the independent scalar from a translated UTF-8 read. |
| `955cad3d63`, `21caefd88e` | Prove independent general number agreement on exact consumed spans. |
| `5c3f564216` | Connect every decoded index to a finite encoder walk and prove canonical scalar-root output. |
| `2586b98821`, `93e5362c64` | Prove literal UTF-8 bodies, surrogate scalars and mixed literal and short escape chunks. |
| `d2aea88042` | Prove canonical number readiness for mantissas, exponents and the complete zero scan. |
| `37ced8afc0`, `ea8f8eb75d` | Prove that each returned row retains its source reads and supplies its local encoder opening. |
| `8368ec14a2`, `9ce4751e51` | Prove uniqueness of the decoded indexed value and exact recursive canonical emission. Check complete translated document examples. |
| `adfbccd496`, `d72badfdcb`, `6eb947f797` | Prove string-source agreement and completeness for both modes. Check a mixed string that contains all supported escape families. |
| `b4cbdfddb9` | Prove completeness of the translated canonical number scanner against the independent grammar. |
| `004086219a` | Verify one-slot public decoding of canonical number and string roots. |
| `d12777c1b4` | Verify scalar round trips, general number completeness and refusal comparison bounds. |
| `7464074d26` | Verify that canonical execution supplies the independent wire grammar. |
| `d755de0c29` | Verify the general wire grammar and rerun the reference benchmarks. |
| `e7c303b7ef` | Prove depth, string, member and distinct-node bounds on the returned value. |
| `8a0dc5036d` | Connect the grammar's scalar value to the returned index and check an exact array token trace. |
| `cf729801b7` | Prove recursive wire-to-index agreement, bounded acceptance soundness and canonical uniqueness across the interface. |
| `e54bf25d1e` | Prove scalar completeness and the translated reads and mutations used in a successful trace. |
| `8bd6b561dc` | Prove full bounded decoder completeness, recursive canonical rendering and redecoding, and a nested translated round trip at exact limits. |
| `52ab7ba284` | Account for scanner work on both accepted and refused runs and state the public grammar equivalences. |

## Open

1. The workspace glob includes the crate without a members edit. Cargo
   generates a lockfile entry for the new member. The root lockfile is outside
   this lane's permitted change scope.
