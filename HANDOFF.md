# TLS Rust engine handoff

## Done

- The AEAD adapter declares the installed expansion. The direction constructor checks the RFC ceiling, and sealing supplies the cipher with exactly the record extent. Tests cover eight-, sixteen- and 255-octet expansions and verify that unused backing octets remain untouched.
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
| `TlsRust.Exporter.label_ascii` | The translated scan accepts exactly the nonzero ASCII octets. |
| `TlsRust.Exporter.exporter_step`, `early_exporter_step` | Taken appends precisely the spec's export output under the matching key, hash and context. Refused preserves the exact Rust state and excludes every spec transition for the input. The relation carries the hash-sized master secret invariant, and the cryptographic primitives meet `HkdfOk`. |
| `TlsRust.Reassembly.starts`, `clear`, `pending` | The translated constructor and reset establish an empty staging relation. Reading staged bytes yields their exact spec view. |
| `TlsRust.Reassembly.wire_length`, `boundary_tag` | A complete header measures the spec's 24-bit frame length. The translated boundary test classifies exactly the decoded message types that may change keys. |
| `TlsRust.Reassembly.direct`, `first_partial`, `collect_body` | A complete in-record frame yields the exact split with scratch unchanged. A first partial frame with a complete header retains the actual prefix. Body collection after the header retains the exact proper prefix or assembles the spec frame and returns the position of the unconsumed suffix. |
| `TlsRust.Reassembly.next` | For any in-range offset and related staging state, including a split header, the translated entry point returns the exact incomplete prefix, a whole assembled frame and remaining suffix, or a whole in-record range with scratch unchanged. |
| `TlsRust.Sequence.write_available_agrees` | The translated write check accepts exactly within the spec's protected-record sequence budget, reserving the last permitted record for control. |
| `TlsRust.Sequence.advance_agrees` | An unexhausted direction increments the mathematical sequence, including from the last `u64` nonce to exhaustion, and preserves the installed cipher, IV and limits. |
| `TlsRust.Sequence.seal_limit_refuses` | Outside that write budget, `seal` reports `SequenceLimit` and returns the exact original traffic state and buffer. |
| `TlsRust.Sequence.new_expansion` | A direction starts at sequence zero with exactly the cipher's declared expansion if it is at most 255 octets, and construction is refused otherwise. |
| `TlsRust.TicketProofs.insert_discards_zero` | Insertion with zero lifetime returns the discard outcome and the exact original cache for any owner and cache state. |
| `TlsRust.TicketProofs.deadline_agrees` | At every representable millisecond, the translated deadline is due exactly when the ticket validity predicate in `Step.tick` is false. |
| `TlsRust.TransportProofs.tick_clock_refuses` | A clock overflow returns `false` and the exact original transport. The trusted clock contract excludes overflow. |
| `TlsRust.TransportProofs.tick_erased_step` and `wake_erased` | An in-range tick on an erased endpoint gives a related spec transition. The erased endpoint has no ticket wake. |
| `TlsRust.TransportProofs.ticks_do_not_establish_obligation` | A supported initial client run with a one-millisecond tick at every index violates `TlsEngine.Obligation`. |

The two terminal methods and drain are total on the stated relation. `ReadRep` delegates the running connection fields to a live-state relation, and fixes the full post-erasure state. A concrete full-state relation for a running client or server is open.

`TlsRust.Control.initial_ccs_refusal_witness` runs the translated progress, ticket and transport constructors and observes a CCS refusal. `TlsRust.Control.ccs_witness` stages the supported spec fixture's actual encoded ClientHello in the Rust connection, executes the translated CCS step and drain through their theorems, and decodes the emitted wire bytes with the translated record decoder. The send of the first ClientHello has yet to be connected to this fixture.

`TlsRust.Control.exporter_witness` stages the client spec run's connected state. `TlsRust.Control.early_exporter_witness` stages the server ticket run after its PSK ClientHello. Each runs the translated exporter and FIFO drain through the step theorems, with a checkable HKDF instance implementing the fixture crypto. The Rust tests separately use the actual SHA and HKDF implementations. The corresponding Rust handshakes remain open.

`TlsRust.Reassembly.direct_witness` runs the translated constructor and framer on a structurally short ServerHello followed by another byte. The framer returns the five-byte frame and leaves the trailing byte for the caller. `TlsRust.Reassembly.split_header_witness` runs the translated entry point on two fragments and checks the assembled bytes and exact suffix position. Native tests also assemble a 70,000-byte body across 1,460-byte fragments, starting with the header split across records and no preallocated scratch.

Witnesses `TlsRust.application_witness` and `TlsRust.overflow_witness` execute the translated raw decoder on a one-byte record and an oversized header. `TlsRust.TransportProofs.truncation_witness` uses the translated constructor, transport-end method and FIFO pop at the spec's supported client fixture and observes `TruncatedEnd`. `TlsRust.Sequence.last_nonce_witness` checks application refusal, control availability and exhaustion at the last nonce. `TlsRust.TicketProofs.deadline_witness` computes the first invalid millisecond of a concrete ticket. Complete translated client and server handshake runs remain open.

## Open, in order

The implemented input theorems cover `TransportEnd`, `TransportFailure`, `ChangeCipherSpec`, `Exporter` and `EarlyExporter` over the stated transport and live-state projections. `Record` and `Tick` have partial proofs.

1. Connect full endpoint state, transport and input dispatch. Implement the admitted `Record` path and prove it with the existing admission and framing lemmas. Relate the buffered fragment's epoch to the read traffic epoch before accepting a continuation. Implement and prove `Application`, `EarlyApplication`, `Close`, `Cancel` and `InternalFailure`. CCS and both exporter entry points have two-sided local proofs.
2. Implement and prove `Send`, `SendFlight`, `AbortNegotiation` and `PrepareShare`. Prove `Tick` on live states by relating the stable ticket slots, expiry heap and logical order to the spec's filter. Supply the concrete live-state relation and checked crypto and codec contracts.
3. Prove full Starts, Holds, Room, Wake and the machine-level theorem. Exercise it with translated client and server runs.
4. Benchmark the resulting endpoint with populated tables and real handshake and record paths.

## Benchmark

Release build on AMD Ryzen 9 9900X, one pinned CPU. Two `perf stat` runs at 300,000 and 600,000 operations. Instructions are the count increase divided by 300,000. Time and allocation columns use the 600,000-operation run. The AES rows use `fictionet-crypto` AES-128-GCM and include seal plus open in place. The record rows isolate framing and counter work with a no-op cipher. Reassembly uses one 16,384-byte message across twelve 1,460-byte fragments or shorter tails. Buffers and ciphers are created before measurement.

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

## Spec integration findings

- The TLS protocol codec's general `RecordHeader` and `PlaintextRecord` apply legacy-version and content-type checks before delivery. The engine's `decodeRecord` preserves those fields and chooses alerts after framing. Keep the raw decoder or expose an equivalent unchecked envelope in the codec. RFC 8446 sections 5.1, 5.2 and Appendix D.1.
- `AeadServicesOk` constrains the seal length. A full in-place open bridge also needs a service law that successful decryption removes exactly `SuiteInfo.expansion` bytes, and hence no ciphertext shorter than that expansion can authenticate. This can be a crypto implementation hypothesis or an additional service clause. Keep existing failure and alert rules. RFC 8446 sections 5.2–5.4.
- `LocalTurn` and `Obligation` require local progress across an infinite run. `Step.tick` permits a tick in the initial client state indefinitely. A two-sided input proof alone cannot establish `Obligation`. A local scheduler must eventually submit a legal flight or terminate, with a stated assumption about downstream effect draining. RFC 8446 sections 4.1.2 and 4.3–4.6.
- The primitive nonce implementation covers the 12-byte nonce used by the benchmarked cipher. The spec's `Supported` contract admits other widths. The connection bridge needs either a suite-indexed nonce width implementation or an explicit supported-profile hypothesis. RFC 8446 section 5.3.
- The old scratch buffer's `Room` error refused spec-enabled fragmented bodies. Scratch now grows only with the octets actually received and is reused. Boundary checking previously happened before codec validation, so it could skip the spec's malformed-body case and emit alert 10 where the only applicable case emits 50. The framer now gives the complete message to the codec first. RFC 8446 sections 4, 5.1 and 6.2.
- The merged spec now checks that a pending fragment was buffered under the current read epoch. The framer relates bytes only. The receive path must carry the epoch and enforce the check before advancing a fragmented handshake. RFC 8446 section 5.1.
- The spec lane's review notes that `Step.invalidSelectedBinder` handles `Send` while a singleton `SendFlight` with the same invalid selection can have no transition. Use the direct transition for singleton flights in the spec or add the corresponding flight abort. RFC 8446 sections 4.2.11 and 4.2.11.2.
- The spec lane's review also found that `SendChunks` and `Transition.input` require all wire effects of a handshake message to fit in one transition. At the supported minimum of six slots with a zero ticket limit, a Certificate spanning more than six maximal records can never be sent even with an empty FIFO. A spec send cursor with incremental record emission would let a finite queue handle the protocol's full message range. RFC 8446 sections 4.4.2 and 5.1.

## Review verdicts

- Handshake alert precedence. Confirmed on the reviewed tree. `7069bb72b8` moved the boundary decision out of the framer and returns complete bytes plus the exact record position. Direct and fragmented frame regressions pass. The receive path still needs to show the actual decode_error and unexpected_message outcomes. RFC 8446 sections 5.1 and 6.2.
- AEAD expansion. Confirmed and fixed by binding the expansion to the cipher provider and passing only the record extent. RFC 8446 section 5.2.
- Zero-lifetime tickets. Confirmed and fixed at table admission, before reserving a slot or timer. The endpoint ticket effect remains to be implemented. RFC 8446 section 4.6.1.
- Workspace lockfile. Confirmed in the clean starting worktree with `cargo check --locked -p fictionet-engine-tls`. The single generated package entry restores locked verification locally. Committing it requires an exception to the workspace file scope.
