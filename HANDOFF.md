# TLS Rust engine handoff

## Done

- `175357b147` connects the translated regular write key to `SendRecord`. `Close`, `Cancel` and `InternalFailure` now have two-sided step theorems for plaintext, protected, write-closed, exhausted and erased cases, including full-queue behavior. The proof checks the transmitted header and nonce and invokes an AEAD contract on the exact header and inner plaintext. The key relation for the current cipher profile uses 12-octet IVs. The verification record `../engine-tls-target/verify-runs/1795022349977131592.json` names this worktree and reports zero translation axioms.
- Merged TLS history at `81a1ee81c1`. It includes the singleton ServerHello flight abort for a bad PSK binder and the X.509 identity and path-failure distinction. The full TLS engine proof package builds against this revision with `lake build --wfail`. The spec files match their upstream versions.
- `d2599c6203` fixes cipher expansion and zero-lifetime ticket admission. The review gate passed with an empty package axiom report. `89caea1269` merges TLS spec `1787c0a564` and its transport-specific negotiation rules. Both gate records identify this worktree.
- `6dbe474ad3` merges main `efc79a8126`. `bafa82efbb` and `0bce17654d` merge TLS history at `a215b54a49` and `f8303b79e7`.
- `dac0b71f5f` merges main `5d3e2f1069`. The gate on this tree and the TLS engine changes passed with an empty axiom report in `../engine-tls-target/verify-runs/1795017957262346105.json`. The record names this worktree. The gate used isolated checkouts of the pinned revisions and byte-identical copies of the pinned binaries after the supplied shared cache failed in `1795016848355788908.json`.
- `b6954eaeb3` adds the contiguous handshake syntax decoder, read-epoch staging, record admission and framing, warning and fatal alert sends, and the corresponding proofs and witnesses. The trial merge of TLS history `71e2eeeaa2` failed the same gate at `TlsEngineSpec.lean:2837` in `x509Service_ok`, where `matches` is parsed as a keyword. The failed record is `1795019954343928654.json`. The branch retains the verified TLS history at `f8303b79e7`.
- The admitted record path now runs the raw envelope parser. It keeps the owner for both a blocked record and a complete record, returns the exact decode alert for malformed records, and parses neither ignored nor blocked records.
- The receive staging path records the read epoch, checks it before taking continuation bytes, and decodes the complete handshake body before checking key-change alignment. The TLS codec crate supplies a syntax-only view of all ten TLS 1.3 handshake bodies, leaving version, compression, extension duplication, ticket lifetime and KeyUpdate value to the engine's checks.
- Local `Close`, `Cancel` and `InternalFailure` now run in Rust. Close and cancel preflight the exact FIFO room, use the regular write key and preserve the read half. Internal failure replaces the full queue, erases the session and sends an alert only when the write half can carry it. Plaintext alerts are inline. Protected alerts allocate one small output buffer.
- This continuation passes 19 TLS engine tests, 37 TLS protocol codec tests, strict engine Clippy, package formatting, Aeneas generation and check, and `lake build --wfail`. The protocol codec's existing diagnostic and test code still reports four Clippy warnings under `-D warnings`. The shared Lean cache had concurrent missing and incompatible `.olean` files. A copy of the pinned backend and its dependency cache under `engine-tls-target/lean-backend` gave a clean build.
- The AEAD adapter reports the installed instance's expansion at key installation. This supports cipher variants of different widths in one adapter type. The direction constructor checks the RFC ceiling, and sealing supplies the cipher with exactly the record extent. Tests cover eight-, sixteen- and 255-octet expansions and verify that unused backing octets remain untouched.
- Ticket insertion discards a zero-lifetime offer before reserving a table slot or timer, and reports that outcome separately from retention. The one-slot test discards at the issuance time, retains a live ticket at the same time, and verifies that a later discard leaves the full cache unchanged.
- The continuation merged main at `e186a5e884`, `9be173b9e7`, `0a52c6c621`, `017a3e635c` and `3b1fbe3413`. It merged the TLS spec at `f0b30e3162`, `c2078668f1`, `fc2fde7bed` and `dd957ffaed`. The last main and TLS spec merges are `dd914885cd` and `e76d6618a4`.
- Continuation implementation commits are `94cfb21412` (compatibility CCS and record admission), `a41d9f4d53` (normal and early exporters), `7069bb72b8` (reassembly storage and retained ranges) and `3a88fffe79` (the full framing entry point and split-header witness).
- TLS control now shares the live ticket session and FIFO with the transport. It retains the first ClientHello as owned octets, checks the role-specific Finished flag for outgoing compatibility CCS, and preserves a refused record owner across the client's 0.5-RTT window. The read-closed and erased cases discard the record without parsing.
- The normal and early exporters use separate inline master secrets and hashes. Rust checks availability, label syntax, output length and queue capacity before calling the HKDF contract. The two hash calls and expansions are checked against the spec under primitive service laws. The Rust tests compare SHA-384 and SHA-256 results to the SDK's TLS exporter and exercise label and capacity boundaries.
- Handshake reassembly retains only octets that arrived, reuses backing storage, and accepts the full 24-bit length range. Complete messages in one record stay in place. The first partial record with a complete header measures the header once and copies one contiguous range. Key-change alignment is checked by tag after decoding.
- Fast-forwarded `rebuild/engine-tls` to main `46552cffa1`. Merged TLS history `dd43e28e6e` in `ba4ad33472`, `8bf53422c4` in `ab8a13d87d`, `38c3ccde71` in `f5480d7fe2`, `971748a8bb` in `9fd59aa465`, and `ce08484815` in `a9133b783b`.
- Started the Rust crate in `engines/tls-engine` so its Aeneas output and Lake manifest can be built without touching the concurrently edited spec package in `engines/tls/verification`.
- Ported the spike's nonce and in-place record protection, added the raw record envelope decoder and generalized the AEAD expansion and sequence budget. Handshake framing exposes direct or assembled bytes for validation prior to transcript updates.
- The Rust input type lists all 16 spec constructors. Handshake commands carry typed message tags and owned presentation bytes. Validation of those bodies against the protocol codec is pending.
- Added a bounded transport effect queue with authenticated read end, truncation, transport failure, FIFO drain, and output availability. The cold owner of live protocol state is generic and is dropped on fatal transport failure.
- The session clock uses core `TimerTable` for resumption ticket deadlines. Tickets stay in stable slots, and one compaction of slot indices preserves the logical order after expiry. A tick with no due timer checks the heap head. `Wake` reads its next deadline.
- Thirteen Rust tests, package formatting, docs, Aeneas generation and check, and `lake build --wfail` passed. The first run's unfiltered Clippy invocation reported existing `fictionet-core` warnings. `cargo clippy -p fictionet-engine-tls --all-targets --no-deps -- -D warnings` passed for the TLS crate.
- `cargo xtask verify engine-tls` passed after each implementation step and after merging the client retry spec. The gate records in `../engine-tls-target/verify-runs` name this worktree, including `1795010574347415832.json` for the merged spec. The package's axiom report is empty.
- Cargo regenerates the crate's workspace lockfile entry during builds. The committed workspace edit is limited to the allowed members line.

## Proved over Aeneas output

| Theorem | Statement |
| --- | --- |
| `TlsRust.decode_agrees` | On every input slice, the decoded envelope or alert agrees with `TlsEngine.decodeRecord`, and the successful length equals the payload length. |
| `TlsRust.TransportProofs.transport_starts` | The translated transport constructor relates to `TlsEngine.initial` given the initial live-state representation, the clock origin and a matching queue capacity of at least six. |
| `TlsRust.TransportProofs.transport_end_step` | Every related state takes a transport read end and gives a related result of `TlsEngine.Transition`. A clean end keeps the queue and live state. Truncation erases the live state and replaces the pending effects. |
| `TlsRust.TransportProofs.transport_failure_step` | Every related state takes transport failure and gives a related result of `TlsEngine.Transition`. An authenticated read end suppresses truncation. Repeated failure preserves the remaining queue. |
| `TlsRust.TransportProofs.drain_step` | Every related state takes a drain with the same optional head and related tail. |
| `TlsRust.TransportProofs.holds_agrees` | The translated output port holds an effect exactly when the spec output queue is nonempty. |
| `TlsRust.Control.output_room` | For any machine-representable append count, the translated output-room query is true exactly if the spec queue plus that count fits. |
| `TlsRust.Control.ccs_wire` | The translated constant is the protocol codec's serialization of a plaintext compatibility CCS record. |
| `TlsRust.Control.change_cipher_spec_step` | Taken appends the compatibility CCS wire event and preserves the whole related live state. Refusal means no enabled spec transition and leaves the exact Rust state unchanged. |
| `TlsRust.Control.admit_record` | A closed read half or erased connection takes the unchanged ignored-record step. A client waiting to send its own Finished returns the same owner with no enabled record transition. Remaining records enter the processor with the original owner. |
| `TlsRust.Control.frame_record_agrees` | The translated intake composes that admission rule with the raw decoder. An admitted envelope gives exactly the spec's raw record or its decode alert. |
| `TlsRust.Exporter.label_ascii` | The translated scan accepts exactly the nonzero ASCII octets. |
| `TlsRust.Exporter.exporter_step`, `early_exporter_step` | Taken appends precisely the spec's export output under the matching key, hash and context. Refused preserves the exact Rust state and excludes every spec transition for the input. The relation carries the hash-sized master secret invariant, and the cryptographic primitives meet `HkdfOk`. |
| `TlsRust.Reassembly.starts`, `clear`, `pending` | The translated constructor and reset establish an empty staging relation. Reading staged bytes yields their exact spec view. |
| `TlsRust.Reassembly.wire_length`, `boundary_tag` | A complete header measures the spec's 24-bit frame length. The translated boundary test classifies exactly the decoded message types that may change keys. |
| `TlsRust.Reassembly.direct`, `first_partial`, `collect_body` | A complete in-record frame yields the exact split with scratch unchanged. A first partial frame with a complete header retains the actual prefix. Body collection after the header retains the exact proper prefix or assembles the spec frame and returns the position of the unconsumed suffix. |
| `TlsRust.Reassembly.next` | For any in-range offset and related staging state, including a split header, the translated entry point returns the exact incomplete prefix, a whole assembled frame and remaining suffix, or a whole in-record range with scratch unchanged. |
| `TlsRust.Reassembly.epoch_agrees`, `epoch_rejects` | The Rust key-epoch check agrees with spec epoch equality. A nonempty continuation under a different key returns alert 10 and leaves staging unchanged. |
| `TlsRust.Reassembly.alignment_after_body_decode` | A complete frame's malformed and unknown decoder outcomes give alerts 50 and 10 respectively. The alignment test can reject only a successfully decoded body. |
| `TlsRust.Alerts.plaintext_wire` | The inline alert record is the spec codec's plaintext serialization for every level and description. |
| `TlsRust.Alerts.internal_failure_step_plain_or_closed` | On plaintext-write or write-closed states, the translated InternalFailure step erases the connection and replaces the FIFO with exactly the spec's fatal effects. After erasure it refuses without mutation and no spec step exists. |
| `TlsRust.Seal.nonce_agrees`, `header_agrees` | The translated IV XOR and header writer agree byte-for-byte with the RFC nonce and header encodings for a 12-octet IV. The header writer preserves the remaining octets. |
| `TlsRust.Seal.unpadded`, `protected_alert` | Unpadded protected sealing advances the nonce once and emits the exact header and installed AEAD result on the correct inner plaintext. Protected alert writes run that same path on the two alert octets. |
| `TlsRust.Alerts.close_step`, `cancel_step` | A taken warning alert maintains the write-key, fragment and cancellation relation, preserves the read direction and appends the exact FIFO effects in order. A refusal keeps the Rust endpoint unchanged and excludes all spec steps for that input. |
| `TlsRust.Alerts.internal_failure_step` | With the regular write-key representation, fatal termination uses the current key or the appropriate closed/exhausted case, erases the connection, and replaces the FIFO with the spec effects. Refusal preserves the exact Rust state and excludes a spec step. |
| `TlsRust.Sequence.write_available_agrees` | The translated write check accepts exactly within the spec's protected-record sequence budget, reserving the last permitted record for control. |
| `TlsRust.Sequence.advance_agrees` | An unexhausted direction increments the mathematical sequence, including from the last `u64` nonce to exhaustion, and preserves the installed cipher, IV and limits. |
| `TlsRust.Sequence.seal_limit_refuses` | Outside that write budget, `seal` reports `SequenceLimit` and returns the exact original traffic state and buffer. |
| `TlsRust.Sequence.protect_alert_limit_refuses` | An exhausted alert key returns no wire buffer and the exact original traffic direction. |
| `TlsRust.Sequence.new_expansion` | A direction starts at sequence zero with exactly the cipher's declared expansion if it is at most 255 octets, and construction is refused otherwise. |
| `TlsRust.TicketProofs.insert_discards_zero` | Insertion with zero lifetime returns the discard outcome and the exact original cache for any owner and cache state. |
| `TlsRust.TicketProofs.deadline_agrees` | At every representable millisecond, the translated deadline is due exactly when the ticket validity predicate in `Step.tick` is false. |
| `TlsRust.TransportProofs.tick_clock_refuses` | A clock overflow returns `false` and the exact original transport. The trusted clock contract excludes overflow. |
| `TlsRust.TransportProofs.tick_erased_step` and `wake_erased` | An in-range tick on an erased endpoint gives a related spec transition. The erased endpoint has no ticket wake. |
| `TlsRust.TransportProofs.ticks_do_not_establish_obligation` | A supported initial client run with a one-millisecond tick at every index violates `TlsEngine.Obligation`. |
| `TlsRust.TransportProofs.zero_tick_scheduler_counterexample` | The translated initial transport with an empty constructed cache repeatedly takes zero-duration ticks with the exact same state and clock. The corresponding supported spec run violates `TlsEngine.Obligation`. |

The two terminal methods and drain are total on the stated relation. `ReadRep` delegates the running connection fields to a live-state relation, and fixes the full post-erasure state. A concrete full-state relation for a running client or server is open.

`TlsRust.Control.initial_ccs_refusal_witness` runs the translated progress, ticket and transport constructors and observes a CCS refusal. `TlsRust.Control.ccs_witness` stages the supported spec fixture's actual encoded ClientHello in the Rust connection, executes the translated CCS step and drain through their theorems, and decodes the emitted wire bytes with the translated record decoder. The send of the first ClientHello has yet to be connected to this fixture.

`TlsRust.Control.exporter_witness` stages the client spec run's connected state. `TlsRust.Control.early_exporter_witness` stages the server ticket run after its PSK ClientHello. Each runs the translated exporter and FIFO drain through the step theorems, with a checkable HKDF instance implementing the fixture crypto. The Rust tests separately use the actual SHA and HKDF implementations. The corresponding Rust handshakes remain open.

`TlsRust.Reassembly.direct_witness` runs the translated constructor and framer on a structurally short ServerHello followed by another byte. The framer returns the five-byte frame and leaves the trailing byte for the caller. `TlsRust.Reassembly.split_header_witness` runs the translated entry point on two fragments and checks the assembled bytes and exact suffix position. Native tests also assemble a 70,000-byte body across 1,460-byte fragments, starting with the header split across records and no preallocated scratch.

`TlsRust.Reassembly.alert_precedence_direct_witness` and `alert_precedence_fragmented_witness` run the translated handshake receiver and codec. An EndOfEarlyData with a nonempty body produces decode_error (50). An empty EndOfEarlyData with trailing record content produces unexpected_message (10). Each outcome is checked with a whole header and with a two-record split. The native tests separately check ClientHello in both storage paths.

`TlsRust.Control.initial_internal_failure_witness` starts the translated progress, exporters, ticket cache and transport on the supported client fixture. It takes InternalFailure through the two-sided theorem and drains the exact fatal plaintext record `[21, 3, 3, 0, 2, 2, 80]`.

`TlsRust.Control.protected_close_witness` stages the supported spec fixture's connected client state. It installs that fixture's verified AEAD model through the translated key constructor, runs the translated close through `close_step`, and drains the protected wire effect ahead of the close marker. The final state preserves the read half. The fixture models framing and queue behavior with identity encryption.

Witnesses `TlsRust.application_witness` and `TlsRust.overflow_witness` execute the translated raw decoder on a one-byte record and an oversized header. `TlsRust.TransportProofs.truncation_witness` uses the translated constructor, transport-end method and FIFO pop at the spec's supported client fixture and observes `TruncatedEnd`. `TlsRust.Sequence.last_nonce_witness` checks application refusal, control availability and exhaustion at the last nonce. `TlsRust.TicketProofs.deadline_witness` computes the first invalid millisecond of a concrete ticket. Complete translated client and server handshake runs remain open.

## Open, in order

The implemented input theorems cover `TransportEnd`, `TransportFailure`, `ChangeCipherSpec`, `Close`, `Cancel`, `InternalFailure`, `Exporter` and `EarlyExporter` over the stated transport and live-state projections. `Record` and `Tick` have partial proofs. `Send`, `SendFlight`, `AbortNegotiation`, `Application`, `EarlyApplication` and `PrepareShare` have input representations and need implementation and step theorems.

1. Connect full endpoint state, transport and input dispatch. Continue admitted `Record` after `frame_record` with record checks, key selection, trial decryption, and content delivery. Connect the epoch-checked `Receiver` to handshake consumption and the fatal output path. Implement and prove `Application` and `EarlyApplication` using the unpadded sealing proof.
2. Implement and prove `Send`, `SendFlight`, `AbortNegotiation` and `PrepareShare`. Prove `Tick` on live states by relating the stable ticket slots, expiry heap and logical order to the spec's filter. Supply the concrete live-state relation and checked crypto and codec contracts.
3. Prove full Starts, Holds, Room, Wake and the machine-level theorem. Exercise it with translated client and server runs.
4. Benchmark the resulting endpoint with populated tables and real handshake and record paths.

## Benchmark

Release build on AMD Ryzen 9 9900X, one pinned CPU. Two `perf stat` runs at 300,000 and 600,000 operations. Instructions are the count increase divided by 300,000. Time and allocation columns use the 600,000-operation run. The AES rows use `fictionet-crypto` AES-128-GCM and include seal plus open in place. The record rows isolate framing and counter work with a no-op cipher. Reassembly uses one 16,384-byte message across twelve 1,460-byte fragments or shorter tails. Buffers and ciphers are created before measurement.

Build the benchmark with `cargo bench -p fictionet-engine-tls --bench records --no-run`. Run the reported binary under `taskset -c 5 perf stat -e instructions:u` with a mode and iteration count. `record` and `aes` also take the payload size. The TLS syntax modes are `hello` and `hello-split`. `ticket-replace` keeps the cache populated and `driver` measures the loop overhead.

| Operation | Instructions/op | ns/op | Allocations/op |
| --- | ---: | ---: | ---: |
| Driver | 5 | 0.37 | 0 |
| Record round trip, 1,460 bytes | 95 | 3.99 | 0 |
| Record round trip, 16,384 bytes | 95 | 3.37 | 0 |
| AES-128-GCM round trip, 1,460 bytes | 10,802 | 994.35 | 0 |
| AES-128-GCM round trip, 16,384 bytes | 94,086 | 7,893.14 | 0 |
| Fragmented handshake message | 1,764 | 127.83 | 0 |
| Check expiry with 32 live tickets | 31 | 1.68 | 0 |
| Expire and replace one of 32 live tickets | 1,020 | 52.10 | 0 |

`Traffic` is 48 bytes with the no-op cipher and 896 bytes with AES-128-GCM. The earlier reassembly layout was 40 bytes plus its scratch backing. The 32-slot ticket cache with 64-byte values is 3,120 bytes including the heap and order array. The replacement workload advances the clock by one millisecond each time and has a full cache after each replacement. Raw logs are in `../engine-tls-bench.log` and `../engine-tls-ticket-bench.log`.

The current reassembly path measured 1,857 instructions and 149.73 ns per 16,384-byte body across twelve fragments, with zero allocations using reused scratch capacity. Its descriptor is 32 bytes. The slower fragment path accommodates arbitrary legal TLS handshake lengths and still reads a complete message in place. Pinned CPU 5, 300,000 and 600,000 iterations. Raw measurements are in `../engine-tls-reassembly-bench.log`.

The current control benchmark keeps 15 of 16 effect slots occupied and drains one effect per iteration. The CCS path measured 112 instructions and 4.76 ns per pair with no allocation. The real SHA-384 exporter measured 61,643 instructions, 2,503 ns and one allocation per pair with a 64-byte context and 96-byte output. The driver measured 5 instructions and 0.30 ns. The control endpoint with exporter storage measured 1,144 bytes with four ticket slots and unit protocol state. Pinned CPU 5, 300,000 and 600,000 iterations. Raw measurements are in `../engine-tls-exporter-bench.log`.

The contiguous ClientHello syntax path measured 408 instructions and 25.48 ns for a direct 112-byte frame, and 634 instructions and 47.80 ns when the header spans two records. The receiver is 40 bytes plus reusable scratch. Both paths measured zero allocations per operation. The initial streaming-layout measurement was 28,204 and 28,438 instructions, respectively. Raw measurements are in `../engine-tls-contiguous-bench.log` and `../engine-tls-current-bench.log`.

After binding the expansion to the AEAD provider, the 1,460-byte framing round trip measured 95 instructions and 4.28 ns, the AES-GCM round trip measured 10,806 instructions and 1,010.84 ns, and full-cache ticket expiry and replacement measured 1,023 instructions and 47.15 ns. All three had zero allocations.

The latest release run used the same pinned CPU and two-count subtraction. Each row had zero allocations per operation. The real cipher is AES-128-GCM. The ClientHello rows exercise only the syntax and staging path.

| Operation | Instructions/op | ns/op |
| --- | ---: | ---: |
| Driver | 5 | 0.26 |
| Record framing round trip, 1,460 bytes | 95 | 3.70 |
| AES-128-GCM round trip, 1,460 bytes | 10,794 | 936.81 |
| ClientHello syntax, 112 bytes | 408 | 20.79 |
| ClientHello syntax with split header | 634 | 40.91 |
| Expire and replace one of 32 live tickets | 1,023 | 47.68 |

## Spec integration findings

- The TLS protocol codec's general `RecordHeader` and `PlaintextRecord` apply legacy-version and content-type checks before delivery. The engine's `decodeRecord` preserves those fields and chooses alerts after framing. Keep the raw decoder or expose an equivalent unchecked envelope in the codec. RFC 8446 sections 5.1, 5.2 and Appendix D.1.
- The protocol codec's diagnostic layouts also enforce negotiation policy during parsing. For example, they reject duplicate extensions and some legacy hello values, while the engine spec preserves them through syntax and checks them later. The contiguous syntax decoder uses the existing codec spans, extension list view and CertificateVerify fields. Its full relation to `TlsEngine.Codec.decode` is open. RFC 8446 sections 4.1.2, 4.1.3, 4.2 and 6.2.
- `AeadServicesOk` constrains the seal length. A full in-place open bridge also needs a service law that successful decryption removes exactly `SuiteInfo.expansion` bytes, and hence no ciphertext shorter than that expansion can authenticate. This can be a crypto implementation hypothesis or an additional service clause. Keep existing failure and alert rules. RFC 8446 sections 5.2–5.4.
- Record backpressure needs the actual effect count. Inbound CCS and skipped early data can take an empty-effect step with a full FIFO, and fatal records can replace the FIFO. The nonterminal refusal path must preserve the authenticated record owner and all Rust state until the derived effects fit. RFC 8446 sections 4.2.10, 5.1 and 6.2, and Appendix D.4.
- `LocalTurn` and `Obligation` require local progress across an infinite run. `Step.tick` permits a zero-duration tick in the initial client state indefinitely, within the Rust clock contract. `zero_tick_scheduler_counterexample` runs the translated constructor and tick and exhibits the corresponding spec run. A scheduler theorem needs to require eventual dispatch of legal local flights or termination, with a stated assumption about downstream effect draining. RFC 8446 sections 4.1.2 and 4.3–4.6.
- The primitive nonce implementation covers the 12-byte nonce used by the benchmarked cipher. The spec's `Supported` contract admits other widths. The connection bridge needs either a suite-indexed nonce width implementation or an explicit supported-profile hypothesis. RFC 8446 section 5.3.
- The old scratch buffer's `Room` error refused spec-enabled fragmented bodies. Scratch now grows only with the octets actually received and is reused. Boundary checking previously happened before codec validation, so it could skip the spec's malformed-body case and emit alert 10 where the only applicable case emits 50. The framer now gives the complete message to the codec first. RFC 8446 sections 4, 5.1 and 6.2.
- The merged spec checks that a pending fragment was buffered under the current read epoch. `Receiver` carries the epoch and checks it before advancing a continuation. The record path must supply the selected read epoch. RFC 8446 section 5.1.
- The upstream `Step.invalidSelectedBinderFlight` now allows the same fatal alert for an invalid PSK binder on a singleton ServerHello flight as `Step.invalidSelectedBinder` does for a single send. The completed upstream revision is `1d875f6bbc`. Rust send dispatch still needs both cases. RFC 8446 sections 4.2.11 and 4.2.11.2.
- The spec lane's review also found that `SendChunks` and `Transition.input` require all wire effects of a handshake message to fit in one transition. At the supported minimum of six slots with a zero ticket limit, a Certificate spanning more than six maximal records can never be sent even with an empty FIFO. A spec send cursor with incremental record emission would let a finite queue handle the protocol's full message range. RFC 8446 sections 4.4.2 and 5.1.

## Review verdicts

- Handshake alert precedence. Confirmed on the reviewed tree and fixed in receive staging by `7069bb72b8` and `b6954eaeb3`. `Receiver` calls the syntax decoder first, with direct and fragmented alert regressions checked in Rust and over the translation. RFC 8446 sections 5.1 and 6.2.
- AEAD expansion. Confirmed and fixed in `d2599c6203` by binding the expansion to the cipher provider and passing only the record extent. RFC 8446 section 5.2.
- Zero-lifetime tickets. Confirmed and fixed at table admission in `d2599c6203`, before reserving a slot or timer. The endpoint ticket effect remains to be implemented. RFC 8446 section 4.6.1.
- Workspace lockfile. Confirmed in the clean starting worktree with `cargo check --locked -p fictionet-engine-tls`. The single generated package entry restores locked verification locally. Committing it requires an exception to the workspace file scope.
