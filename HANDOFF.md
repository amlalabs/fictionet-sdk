# MPTCP Rust engine handoff

Branch `rebuild/engine-mptcp`, worktree `engine-mptcp`. Main
`017a3e635c` was merged as `77106773bc` and main `3b1fbe3413`
as `c1b934cade`. Main `efc79a8126` was merged as `50f3fd3e05`.
Main `5d3e2f1069` was merged as `2243c9bd26`, bringing in the shared
checksum optimization. Main `eaa84bddbf` was merged as `185f365adf`,
bringing in the shared receive buffer changes. `rebuild/lints` is
still outside main's ancestry.
Main `64c137f81d` was merged after the MP_CAPABLE change. The MPTCP
Rust, translation freshness and full Lean checks passed on the merged tree.
The MPTCP spec branch `rebuild/deepfix-mptcp` is still at ancestor
`ebdcb0ec0c`.

## Done

- The DSS crate provides allocation-free 32-bit and 64-bit sequence
  lifting, checksum generation and validation, and immutable mapping
  comparison. The comparison uses the first common subflow byte, avoids
  overflow at either range endpoint, and excludes DATA_FIN from the
  subflow range. The declaration view preserves checksum and wire width.
- The codec parser used by the witnesses translates its DSS length and
  optional-field checks and shares sequence-octet assembly with its
  streaming entry point. The codec changes were necessary to avoid
  opaque calls in Lean on this path.
- The mapping checker now returns distinct pre-origin, checksum-presence
  and checksum-value errors. It requires the MP_CAPABLE checksum decision.
  An infinite mapping with a negotiated checksum requires literal zero
  and skips the payload scan. For finite checks, the pseudo-header uses
  the full sequence residue, including when the lift crosses a 64-bit
  boundary. The caller supplies all covered finite-mapping data in order,
  excluding the DATA_FIN sequence octet. The checked lift takes a
  connection-relative `u64` reference and can output a `u128` offset.
  The full connection still needs to choose and prove an epoch
  representation. The original `resolve` retains the model's zero floor.
- The spec-side counterexamples cover unbounded host reset effects,
  address retries, incarnation slots and both outgoing transmission
  histories. They also cover the empty ACK mapping fit, the blocked
  empty-stream DATA_FIN dispatch and the malformed standalone DATA_FIN
  accepted on receive.
- `ingress::ignore_segment` uses the TCP codec's ordered option spans and
  the caller's original bytes. It returns immediately on a non-SYN and
  looks at only the MP_CAPABLE tag and flags on a SYN. The filter decides
  the legacy whole-segment ignore rule before a future host calls TCP.
  It borrows the decoded option list and allocates nothing. The engine
  depends on the TCP codec for the descriptor type.
  [RFC 6824 §3.1](https://datatracker.ietf.org/doc/html/rfc6824#section-3.1) ·
  [RFC 8684 §3.1](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.1)
- `subflow::project` reads the TCP codec's decoded header directly. It
  projects SSN, subflow ACK, scaled offered window and urgent position
  using the TCP service's lifted positions. SYN uses the peer's initial
  sequence frame and the unscaled window. A `u128` intermediate retains
  a relative lift that wraps above `u64::MAX`. `subflow::progress`
  projects the post-event TCP counters into MPTCP's frame. The proofs
  accept common send and receive frame shifts independently and cover
  every representable argument.
  [RFC 9293 §§3.1, 3.4, 3.8.5](https://www.rfc-editor.org/rfc/rfc9293.html#section-3.1) ·
  [RFC 7323 §2.3](https://www.rfc-editor.org/rfc/rfc7323.html#section-2.3) ·
  [RFC 8684 §3.3.1](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.3.1)
- `dss::standalone_fin` constructs a long-DSN DSS option with wire SSN
  zero, Data-Level Length one and the caller's optional Data ACK. When
  negotiated, the checksum covers the pseudo-header alone.
  `Declaration::fits_segment` takes the original wire SSN separately
  from the lifted declaration. It requires nonempty overlap for a
  finite data mapping and checks the wire SSN and length on an empty
  segment. Start differences avoid overflow at either right edge.
  [RFC 8684 §§3.3.1 and 3.3.3](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.3.1)
- The MPTCP codec emitter checks that DATA_FIN has a nonzero mapping
  length. Its output cursor is cast only after the 40-byte range
  check has succeeded. That replaces the opaque conversion on the
  translated encoder path. The ordinary infinite mapping
  without DATA_FIN still encodes.
  [RFC 8684 §§3.3.1 and 3.3.3](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.3.1)
- `capability::key_identity` derives the MP_CAPABLE token and initial
  data sequence number with one SHA-256 compression. It uses a 64-word
  stack schedule and returns a 16-byte identity. The key is hashed in
  network byte order. A connection can cache the result for a reserved key
  and reuse it for JOIN demultiplexing and DSS coordinates.
  [RFC 8684 §§3.1–3.2](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.1) ·
  [RFC 6234 §§4.1 and 6.2](https://www.rfc-editor.org/rfc/rfc6234.html#section-6.2)

## Review verdicts

- **Active close of an empty stream — confirmed, open in the spec.**
  `Close.active_empty_close_blocks_dispatch` builds a run from
  `Initial` through active open, SYN/ACK and close. The sole path
  is functioning and both windows are positive. DSN 1 and count 0
  follow from the empty send queue. `DispatchAllowed` simultaneously
  demands mapping SSN 1 and 0. `Close.standalone_data_fin_body` shows
  the transition body already emits the required option and arms its
  retry when called on the standalone candidate. Spec proof commit
  `c3abc7e2e8`. [RFC 8684 §3.3.3](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.3.3)
- **DSN promotion changes checksum input — confirmed and fixed in Rust
  and the translated checker proof, `54dbe85316`.** IDSN 1, reference
  zero and long wire DSN zero previously verified with DSN 1. The checker
  now rejects pre-origin lifts and preserves all received bits of every
  valid lift. The current receive model still uses the zero-clamped
  `resolve` for declaration and fallback processing.
  [RFC 8684 §3.3.1, Figure 10](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.3.1)
- **Infinite mapping uses the finite checksum — confirmed and fixed,
  `54dbe85316`.** With DSN and SSN both 1 and zero length, the
  finite algorithm returns `0xfffd`. The checker now requires the
  negotiated field to be zero or the unnegotiated field to be absent.
  [RFC 8684 §3.3.1](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.3.1) ·
  [RFC 8684 §3.7](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.7)

## Open in order

1. In `DispatchAllowed`, add `0 < d.count` to the antecedents of
   the first-path, pre-Data-ACK SSN 1 rule. Keep the standalone DATA_FIN
   requirements of wire SSN 0, Data-Level Length 1 and no payload.
   Add a reachable active-open → close → allowed standalone dispatch
   witness with the emitted DSS option and armed timer. Require
   progress for an empty close on a functioning first path with send
   window, so the conditional dispatch clause in `Progress` cannot
   miss this case.
   [RFC 8684 §3.3.3](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.3.3)
2. Specify host output room. Give `tcpEffects`, `toTcp` and
   `toApp` configured capacities. Reserve the complete batch across
   all three before mutating any socket or incarnation in
   `Parts.hostOf`. Unknown-token JOIN needs one `tcpEffects` slot
   and still emits the required RST with MP_TCPRST when admitted. When
   the batch cannot fit, leave the arrival with its source and the host
   unchanged. Extend admission and `Obligations.host` to ordinary TCP
   arrivals, connection commands and ticks. Prove a complete batch
   fits empty queues and the driver can drain and retry at an
   admissible time.
   [RFC 8684 §§3.2, 3.6, 3.9](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.2) ·
   [RFC 9293 §3.10.7.1](https://www.rfc-editor.org/rfc/rfc9293.html#section-3.10.7.1)
3. Bound retained connection state. Upsert ADD_ADDR retries on repeat
   `(Address ID, address, optional port)`, and decide whether a port
   refresh replaces the prior timer or occupies separately bounded
   storage. Keep the emission and duplicate-ACK rules, cancel only the
   matching retry on echo, and retire retry rows on REMOVE_ADDR. Keep
   live transmission coverage in `sent` and `sentMappings`. Upsert
   exact repeats by path and range and release distinct subflow copies
   after both the Data ACK and live TCP ACKs permit release. `release`
   currently drops the byte prefix while retaining both lists. Retire
   receive mappings on delivery and path retirement once their
   immutable bindings can no longer affect accepted inputs. Preserve
   the MP_FAIL and fallback anchor in a bounded summary. Bound pending
   signaling and endpoint/tuple policy histories before sizing tables.
   [RFC 8684 §§3.3.1, 3.3.2, 3.3.6](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.3) ·
   [RFC 8684 §3.4.1](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.4.1) ·
   [RFC 8684 §3.7](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.7)
4. Specify capacity or caller provision for host incarnations, TCP
   sockets and key snapshots. Reserve a slot for `.start` and
   new-tuple `.socket` and name when a terminal incarnation and a TCP
   socket can be released after consuming pending effects. Refresh
   snapshots from admitted live incarnations outside the recipient
   slot. Bound the snapshots the constructor and `.liveKeys` accept
   by host capacity. Preserve key and tuple ownership and the identities
   of the remaining slots.
   [RFC 8684 §§3.1–3.2](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.1) ·
   [RFC 9293 §3.4](https://www.rfc-editor.org/rfc/rfc9293.html#section-3.4)
5. Fix receive-side mapping validity. Require nonempty TCP data in the
   ordinary overlap branch of `mappingFits`. Keep the standalone
   DATA_FIN exception with **wire** SSN 0 and Data-Level Length 1.
   The branch in `declaration` for empty DATA_FIN currently assigns SSN
   zero before `mappingFits` checks it. Pass the wire SSN through that
   branch or validate it before normalization. Validate a lifted DSN
   before committing either finite or infinite mappings and decide how
   a pre-origin lift is handled on each path. Keep the separate
   length-zero infinite mapping branch and the requirement to use the
   received (or promoted) DSN in the finite pseudo-header. Classify
   length zero with DATA_FIN before entering `receiveInfinite`.
   `receiveMapping` currently treats that combination as a fallback
   offer, even though DATA_FIN must occupy one data-level octet. Keep
   the valid length-zero mapping with DATA_FIN clear. Recheck receive,
   fallback, DATA_FIN and wire conformance proofs.
   [RFC 8684 §§3.3.1, 3.3.3](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.3.1) ·
   [RFC 8684 §3.7](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.7)
   On transmit, align `MptcpEngine.checksum` with
   `MptcpSpec.dssChecksum`. For an empty DATA_FIN at wire DSN 65534,
   the engine emits `0xffff` while the protocol sender calculation
   emits `0x0000`. Preserve the receiver's end-around sum validation.
   [RFC 8684 §3.3.1](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.3.1) ·
   [RFC 9293 §3.1](https://www.rfc-editor.org/rfc/rfc9293.html#section-3.1) ·
   [RFC 1624 §§3 and 5](https://www.rfc-editor.org/rfc/rfc1624.html#section-3)
6. Build and relate the whole Rust state. Use stable physical slots with
   separately represented spec list order, owned payload ranges, and
   core `TimerTable` for connection, subflow and address retries. Keep
   TCP a static generic parameter and bind validated arrival, signaling
   duplicate ACK, initial socket, transmit and progress. Prove Starts,
   both sides of every step, Holds/Room/Wake and the top obligations.
   Exercise handshake, JOIN, reinjection, fallback, timers and
   capacity with translated witnesses, then measure full queues and
   populated connection and subflow tables.
   At TCP branch tip `f1fed97a5f`, `types::Options` projects MSS,
   window scale, timestamps and SACK, while `Outgoing` uses that same
   type. Retain the full ordered option spans at the MPTCP ingress
   boundary, before the TCP projection. The generic TCP service still
   needs an accepted-arrival result, reporting of lifted progress and
   RTO, the signaling duplicate ACK decision inside TCP's validated ACK
   path and an outgoing option carrier. The signaling branch must keep
   window, SACK and ECN processing while excluding duplicate congestion
   accounting before fast retransmit. The transmit contract must reserve
   the TCP and MPTCP option octets together and retain TCP's authority
   over header sequence numbers, FIN and congestion admission.
   [RFC 8684 §§3–4](https://www.rfc-editor.org/rfc/rfc8684.html#section-3) ·
   [RFC 9293 §§3.9–3.10](https://www.rfc-editor.org/rfc/rfc9293.html#section-3.9)

## Coverage

The crate covers DSS primitives, the legacy TCP ingress predicate, the
arrival coordinate projection, the full TCP progress adapter result and
the MP_CAPABLE token and IDSN derivation.
Whole-step Rust proofs, translated connection and host state, Starts,
the full-state relation, Holds/Room/Wake, the generic TCP service
integration and the top theorem remain open. The current spec forces
reachable states beyond any fixed host-state representation, including
under a nonempty entropy service with a single reusable seed. A Rust-only
capacity refusal would violate the host obligations. Both a fixed-clock
run and constant-size input reproduce the output problem. The eventual
run-domain hypothesis for the 64-bit clock (about 584 million years at
millisecond resolution) still needs explicit resource admission in the
host Interface.

Missing incarnation inputs are `liveKeys`, `listen`, `open`,
`packet`, `send`, `dispatch`, `join`, `receive`, `close`,
`fastClose`, `advertise`, `remove`, `priority`,
`handshakeAckError`, `tcpRto`, `tcpProgress`, `recoverSingle`,
`addressInvalid`, `failed`, `pathClosed`, `tick` and `drain`.
Missing host inputs are `start`, `socket`, `tcp`, `input` and
`drain`.

## Proofs and witnesses

Names below are under `MptcpRustProofs`.

- `Capability.round_spec` and `Capability.extend_word_spec` relate a
  translated SHA-256 round and schedule update to the spec's arithmetic.
  `Capability.key_identity_spec` proves normal completion for every
  64-bit key and returns exactly `MptcpSpec.token` and `MptcpSpec.idsn`.
  `Witness.decode_capable_syn_ack` parses a 12-byte v1 MP_CAPABLE
  option carrying key `0123456789abcdef` through the translated codec.
  `Capability.capable_syn_ack_identity` feeds that parsed key to the
  translated derivation and proves the result carries both spec values.
  The Rust known-answer test checks token `55c53f5d` and IDSN
  `570762cd38be9818` for that key and exercises a zero key as well.
- `resolve_spec` gives the model's relative offset for both widths and
  any representable reference. `Dsn.resolve_checked_words` identifies
  the checked lift including refusal before the IDSN.
  `checked_offset_eq_resolve` shows every accepted offset agrees with
  the existing model. `mapping_wire_residue` proves that the Rust
  pseudo-header word from an accepted lift equals the original long
  field or has the original low 32 bits for a short field.
- `checksum_spec` returns the model's checksum for every pseudo-header
  and slice. `checksum_valid_spec` returns the model's Boolean for all
  16-bit fields. `check_mapping_spec` gives the complete four-case
  checked verdict for every mapping, payload and negotiation flag.
- `Mapping.compatible_spec` returns a Boolean for every pair of
  representable declarations, with true exactly when the model's
  `Compatible` holds. `Mapping.empty_segment_mapping_fits`
  shows the model accepts a length-four non-FIN mapping starting at
  SSN 1 on an empty ACK at SSN 2.
- `DataFin.standalone_fin_spec` gives the exact translated DSS value
  for every full DSN, optional Data ACK and checksum mode.
  `standalone_fin_dispatch_checksum` identifies the dispatch
  declaration's checksum for SSN zero, length one and DATA_FIN.
  `Mapping.fits_segment_spec` proves the fit verdict in both directions
  for all lifted coordinates. `Mapping.fits_segment_nonempty` agrees
  with `mappingFits` on nonempty TCP segments. On empty segments the
  wire SSN must still be available to the caller.
- `Ingress.ignore_segment_spec` proves the translated filter returns
  normally for all slices and returns true exactly when `SegmentIgnored`
  holds for the raw options viewed through their spans.
  `Ingress.ignore_event_spec` proves the same equivalence with
  `EventIgnored` when the spec arrival's raw option list corresponds to
  those codec spans.
- `Ingress.v0_syn_ignored`, `Ingress.v1_syn_forwarded` and
  `Ingress.ack_forwarded` prove concrete results of the translated
  filter. The SYN witnesses verify the option-span view against the
  fixture's `TcpSpec.Event` and apply `ignore_event_spec`. Rust tests
  pass the mixed wire options through the actual TCP codec before
  calling the filter. The Lean SYN witnesses supply the codec's
  descriptors for the same layout. The current translated TCP option
  parser has an opaque `RangeInclusive::contains` in its length check.
- `Subflow.relative_words` proves total relative lifting with the TCP
  half-cycle tie and a result below `2 ^ 65`.
  `Subflow.offered_window_spec` proves the exact scaled or SYN window.
  `Subflow.project_words` and `Subflow.progress_words` prove totality
  and exact machine results. `Subflow.project_spec` identifies the four
  coordinate fields of `Interface.segmentOf` for a matching frame and
  decoded header. `Subflow.progress_spec` identifies the entire
  `Interface.progressOf` result for matching TCP counters.
- `Subflow.wrapped_ack_urgent` consumes a wire header through the TCP
  codec's translated fixed-header functions and applies `project_spec`.
  A segment and ACK crossing the 32-bit wrap give offsets 17 and 36,
  a scaled window of 1,048,576 bytes, and urgent position 81. The Rust
  test feeds the same octets through the public TCP parser. The Lean
  witness uses the fixed-header path, which avoids the opaque calls in
  the translated TCP option parser. `Subflow.progress_after_wrap` uses
  sample TCP counters in the same lifted frame and applies
  `progress_spec`, giving ACK 36, receive-next 81 and window 1,048,576.
- The witnesses `Witness.short_mapping_received` and
  `Witness.corrupt_mapping_rejected` parse a wire DSS option with a
  short DSN crossing wrap, an odd payload and DATA_FIN. The correct
  octets return valid offset 19. One changed octet returns a checksum
  error. `Witness.mapping_before_origin` parses a long field which
  used to pass with a clamped checksum input and returns a pre-origin
  error. `Witness.infinite_mapping_negotiation` parses and checks five
  combinations of the zero field, no field and the nonzero finite
  checksum against MP_CAPABLE negotiation.
  `Witness.decoded_mapping_immutable` resolves a parsed short
  declaration and compares it to two overlapping long declarations.
  The matching DSN 20 is compatible and DSN 21 conflicts.
- `Witness.standalone_fin_wire` compares the translated builder output
  to the translated parse of the Rust encoder fixture, then checks its
  wire SSN against an empty segment. `Witness.standalone_fin_nonzero_ssn_rejected`
  parses the same form with wire SSN 7 and rejects it even if the
  declaration's lifted SSN was set to zero.
- `DataFinCodec.fin_guard` decides the exact DATA_FIN sender value
  restriction. `DataFinCodec.encode_standalone_fin` proves the exact
  emitted byte string. `DataFinCodec.standalone_fin_roundtrip` runs the
  translated builder, emitter, parser and fit check on that option.
  `DataFinCodec.emit_rejects_infinite_fin` proves the translated encoder
  returns `Error::Value` for DATA_FIN with the reserved zero length.
- `Close.active_empty_close_blocks_dispatch` and
  `Close.standalone_data_fin_body` give the spec send counterexample
  and evaluate the disabled transmit body. In
  `Close.nonzero_standalone_fin_ssn_accepted`, a reachable connection
  receiving an empty DATA_FIN with wire SSN 7 records FIN at DSN 1
  and advances `rcvNxt` from 1 to 2. These traces run the Lean
  protocol model. `Close.zero_length_fin_enters_fallback` shows that
  setting DATA_FIN on a length-zero mapping changes a reachable
  MPTCP connection to infinite mapping mode.
  `Close.standalone_fin_zero_checksum_words` distinguishes the engine
  transmit checksum from the protocol checksum at the zero residue.
- `Capacity.no_host_effect_bound` shows that every implementation of
  `Interface.Obligations` can accumulate unbounded TCP reset effects
  from repeated valid unknown-token JOINs arriving at one passive
  socket before a drain. `Capacity.no_incarnation_slot_bound` reaches
  exactly any requested number of incarnations with all output queues
  empty. `Capacity.no_finite_host_state_set` shows every finite
  enumeration of host states misses a reachable one.
- `Capacity.address_retries_unbounded` starts at `Initial` and
  refreshes one address after establishing a path, draining each time.
  `Capacity.sent_history_unbounded` starts at `Initial`, establishes
  a path and redispatches one admitted byte at the same time, draining
  after every dispatch. The first trace grows the retry rows arbitrarily
  and the second grows both sent histories arbitrarily.
  `Capacity.no_address_retry_bound` and
  `Capacity.no_transmission_history_bound` transfer the respective counts
  to any implementation satisfying the incarnation obligations.

## Checks

For MP_CAPABLE key derivation, 17 engine tests and four codec tests passed.
Formatting, crate documentation, engine Clippy with `--no-deps -- -D
warnings` and the engine/MPTCP/TCP translation freshness check passed.
Clippy including dependencies reports 34 existing warnings in
`fictionet-core` as errors. The full MPTCP Lean package passed with
`--wfail` in 5,205 jobs through the private Aeneas checkout. Both the
key derivation proof and the translated wire witness use only Lean's
foundational axioms. The Rust and Lean checks also passed after merging
main at `983de565f0`. That commit's Mac gate is waiting for slot 1
with both verifier slots occupied.
[Rust checks](../engine-mptcp-target/tmp/capability-rust-checks.log) ·
[Full Lean build after merge](../engine-mptcp-target/tmp/capability-lean-merged.log) ·
[Mac gate log](../force-all/mac-gate-logs/983de565f0371c78d19f2e3ec6f987d973c7d225.log)

For the DATA_FIN changes, 16 engine and 4 codec tests passed, as did
formatting, documentation, engine Clippy on all targets and codec library
Clippy with `--no-deps -- -D warnings`. Full dependency linting fails on
existing core warnings, and codec test linting fails on two redundant
closures in the shared `codec/tests/drive/mod.rs`.
The engine and both codec translations passed the freshness check. The
translated DATA_FIN codec build completed in 4,975 jobs with `--wfail`.
The encoder path no longer has an opaque integer conversion. The
remaining codec translation axiom is an existing `Option` equality
instance outside these proofs. The full package completed in 5,183
jobs with `--wfail`, including the two new spec counterexamples.
[Translated DATA_FIN witness build](../engine-mptcp-target/tmp/data-fin-codec-roundtrip.log) ·
[Full Lean build](../engine-mptcp-target/tmp/data-fin-lean-final.log)

The package gate passed at `aaddd353be` and recorded this worktree.
It checked 1,802 theorems, with zero depending on translation axioms
and zero declarations without bodies in the engine translation.
[Verification record](../engine-mptcp-target/verify-runs/1795028966043105497.json)

Before the DATA_FIN changes, Rust tests passed for the engine (thirteen)
and MPTCP codec (four). Formatting and
documentation passed. Engine Clippy on all targets and codec library
Clippy passed with `--no-deps -- -D warnings`. Dependency linting fails
on existing core warnings. Codec test linting with `--no-deps` fails on
two redundant closures in the shared `codec/tests/drive/mod.rs`.
The refreshed engine translation and both codec translations passed
the Aeneas freshness check. The DSS and subflow targets passed with
`--wfail` on main `5d3e2f1069`. The translated ingress, DSS and subflow
witnesses depend only on Lean's foundational axioms. The full MPTCP
build passed with `--wfail` in 5,155 jobs using the pinned per-worktree
Aeneas checkout. The first full build used an isolated, source-identical
copy to work around mixed compiler artifacts and concurrent writes in
the shared cache.
[Full Lean build log](../engine-mptcp-target/tmp/subflow-full-pinned.log)

The package gate passed on `2243c9bd26` with `cand6j-env.sh` and the
lane's target directory. The record names the `engine-mptcp` worktree.
The gate checked 1,691 theorems. Zero depend on translation axioms, and
the engine translation contains zero declarations without bodies. The
local ignored Lake manifest points to the pinned per-worktree Aeneas
checkout selected by `cand6j-env.sh`.
[Verification record](../engine-mptcp-target/verify-runs/1795021029611196152.json)

The gate passed after the ingress change for `engines/mptcp/verification`.
The record names this worktree and records those changes. It reports
zero engine translation axioms and zero dependent theorems.
[Ingress gate record](../engine-mptcp-target/verify-runs/1795013491304002837.json)

The earlier gate passed for the engine and codec at `c1b934cade`.
The engine translation has zero
declarations without bodies. The codec has two existing declarations
without bodies, and zero audited theorems depend on them.
[DSS gate record](../engine-mptcp-target/verify-runs/1795010817754383614.json)

The workspace member makes Cargo add a local package entry to the lockfile.
That entry is outside the requested edit scope. A fresh checkout needs an
unlocked Cargo invocation before using `--locked`.

## Measurements

Ryzen 9 9900X, pinned to logical CPU 22. The checksum feeds the shared codec
a 1,460-byte slice. The finite mapping uses a short DSN crossing wrap, a
negotiated checksum and DATA_FIN. The infinite mapping has a negotiated
zero field. The overlap benchmark cycles over 32 populated pairs of
1,460-byte declarations on the same path, with two conflicting pairs.
Each operation compares one pair. The codec sequence field is 16 bytes,
the parsed mapping is 32 bytes and the lifted declaration is 48 bytes.

| Operation | ns/op | Instructions/op | Steady-state allocations/op |
| --- | ---: | ---: | ---: |
| Driver baseline | 0.36 | 6 | 0 |
| Short DSN lift | 1.50 | 34 | 0 |
| DSS checksum, 1,460 bytes | 75.79 | 1,074 | 0 |
| DSS mapping check, 1,460 bytes and DATA_FIN | 79.58 | 1,251 | 0 |
| Infinite DSS mapping and negotiated checksum | 4.91 | 67 | 0 |
| Compare overlapping declarations | 3.06 | 65 | 0 |
| TCP ingress prefilter, non-SYN | 0.74 | 19 | 0 |
| TCP ingress prefilter, mixed SYN | 5.35 | 83 | 0 |
| TCP arrival coordinates | 3.68 | 85 | 0 |
| TCP progress projection | 1.02 | 21 | 0 |
| Standalone DATA_FIN option, negotiated checksum | 4.70 | 50 | 0 |
| Finite mapping fit, 32 TCP segments | 2.08 | 45 | 0 |
| MP_CAPABLE token and initial DSN, x86-64-v3 | 151.98 | 3,363 | 0 |

Times are medians of five runs of two million iterations. Instruction
counts include loop overhead and use the difference from 100,000 to
2,000,000 iterations under `perf stat -e instructions:u` with three
repeats per count. Separate glibc `libmemusage` runs reported the same
10 malloc, three realloc and one calloc calls at both iteration counts
for each workload. Ingress uses 24-byte TCP option descriptors and a
16-octet option area with MSS, padding and two MPTCP options. The SYN
workload alternates a whole-segment ignore at the second MPTCP option
with a full pass through the option list. Each projection cycles through
32 populated records. Arrival headers include
wrapped sequence fields and two URG cases. The decoded header and frame
are 40 bytes each, and the coordinate result is 80 bytes. The progress
counters and result are 32 and 24 bytes, respectively.
[Measurement log](../engine-mptcp-target/tmp/subflow-final-measurements.log)

The standalone builder includes a long Data ACK and constructs the
option value. The fit benchmark alternates overlap on each edge, with
two empty ACKs in its 32-entry fixture. The DSS value is 56 bytes and the
TCP payload interval is 32 bytes. Times for these workloads are medians
of five runs of 50 million calls. This round's driver baseline was
0.45 ns and 6 instructions per call. The same allocation profiling
counts held at both instruction-sampling iteration counts.
[Timing log](../engine-mptcp-target/tmp/data-fin-timings-final.log) ·
[Instruction and allocation log](../engine-mptcp-target/tmp/data-fin-measurements-final.log)

The MP_CAPABLE benchmark hashes a different 64-bit key per call and
computes both outputs in one operation. Run it with `cargo bench -p
fictionet-engine-mptcp --bench dss -- key-identity 2000000` and
`-C target-cpu=x86-64-v3` for the measured target. The driver median
was 0.48 ns with 6 instructions per call. The five key measurements
ranged from 147.87 to 199.44 ns under concurrent builds. Profiling
100,000 and 2,000,000 calls gave 10 malloc, three realloc and one
calloc calls for each process.
[MP_CAPABLE measurement log](../engine-mptcp-target/tmp/capability-v3-bench.log)

## Implementation commits

- `67df7ccc4d` translates the codec's DSS parser without opaque calls in
  the witness path.
- `1fcb8149f2` adds the Rust crate, DSS arithmetic and host queue proof.
- `61c5d2dfa4` adds the mapping checker and translated codec witnesses.
- `a20318b79b` proves unbounded retry rows with drained output.
- `b9bf45508f` implements and verifies immutable mapping comparisons.
- `98750d89d7` proves host slot and transmission history growth and
  demonstrates the empty-ACK fit issue.
- `54dbe85316` fixes checked DSN lifting and infinite DSS checksums.
- `c3abc7e2e8` proves the standalone DATA_FIN send and receive defects.
- `8b6c808e83` verifies the legacy ingress filter against the TCP event.
- `28372d0984` verifies the arrival and progress projections and runs
  the translated TCP fixed-header witness.
- `3c4760a139` implements and verifies the standalone DATA_FIN builder,
  codec round trip, sender guard and finite mapping fit check.
- `aaddd353be` proves the receive-side infinite mapping defect and the
  differing transmit checksum words on a zero residue.
- `5817fb18cc` implements and verifies MP_CAPABLE token and IDSN
  derivation and the translated wire witness.
