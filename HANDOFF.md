# MPTCP Rust engine handoff

Worktree `engine-mptcp`, branch `rebuild/engine-mptcp`. Main at
`9be173b9e7` was merged as `74d45e1087`, and main at `0a52c6c621` was
merged as `fd7bf3abbd`. `rebuild/deepfix-mptcp` at `ebdcb0ec0c` is
already an ancestor and has no subsequent spec changes.

## Done

- Added `fictionet-engine-mptcp` with allocation-free DSS sequence
  lifting and checksums. It uses the MPTCP codec's sequence type and the
  shared `Internet` checksum implementation. The lifted result uses
  `u128` so the last representable reference can resolve beyond one
  64-bit epoch. The input reference accepts a connection-relative
  `u64`; a full connection must choose and prove its epoch representation.
- Changed the MPTCP codec's length check and DSS parser to use comparisons
  and matches. The translation formerly called opaque `RangeInclusive::contains`,
  `Option::map_or`, and `bool::then_some` on the DSS witness path. The
  parser now appends sequence octets directly and shares that operation
  with its existing streaming entry point.
- Main's `MptcpEngine.Interface.RefusalQueue.undrained_join_refusals_unbounded`
  exhibits an unbounded queue in its spec implementation. The new
  `MptcpRustProofs.Capacity.no_host_effect_bound` states the consequence for
  every implementation meeting `Interface.Obligations`, with one passive
  socket and an identical well-formed JOIN SYN per peer event.
- `dss::check_mapping` combines lifting and checksum validation of a parsed
  DSS mapping. The checksum uses the full wire residue even if promotion
  crosses 64 bits. The caller provides the complete mapping payload in order
  and applies checksum negotiation when the field is absent.
- `MptcpRustProofs.Capacity.address_retries_unbounded` starts at `Initial`,
  negotiates MPTCP, then repeats one valid ADD_ADDR command and drains after
  each refresh. For every bound there is a finite run ending above that
  bound in `addressPending` with an empty output queue. The run needs only
  one live path and one advertised identity. `no_address_retry_bound`
  transfers the result to the view of every implementation satisfying
  `Interface.Obligations` at the witness configuration.
- Added `dss::Declaration::compatible` for send and receive mapping
  validation. The comparison uses the first shared subflow byte on one
  path and subtracts ordered coordinates to avoid overflow at a range
  endpoint. It excludes the DATA_FIN sequence octet from the subflow
  range. The declaration view preserves all fields, including checksum
  and wire width.
- `MptcpRustProofs.Capacity.no_incarnation_slot_bound` reaches exactly
  any specified number of incarnations with all three host output queues
  empty. The construction repeats `start` with one seed belonging to the
  entropy service and drains after each start.
  `no_finite_host_state_set` shows that any finite enumeration of
  implementation host states omits such a reachable host. This holds
  even for an implementation that encodes its logical slots indirectly.
- `MptcpRustProofs.Capacity.sent_history_unbounded` starts at `Initial`,
  establishes one path and sends a byte. It repeats the same admitted
  dispatch at the same time and drains immediately after each dispatch.
  Both `sent` and `sentMappings` exceed any proposed bound while output
  ends empty. `no_transmission_history_bound` transfers both counts to
  every implementation satisfying `Interface.Obligations` for the
  witness configuration.

## Open in order

1. Add room to host admission before `Parts.hostOf` steps an input. Size
   `tcpEffects`, `toTcp` and `toApp` in the host configuration and reserve
   space for the complete batch across all three queues before mutating
   any socket or incarnation. In `Parts.tcpEvent` the unknown-token JOIN
   branch needs exactly one `tcpEffects` slot and no other queue slot.
   When room is unavailable, leave the arrival with its source, leave the
   host unchanged, and let the driver drain and retry it. State
   `Obligations.host` for admitted inputs and add an unchanged, no-enabled-
   step result when admission fails. The admitted unknown-token JOIN still
   produces the required RST with MP_TCPRST. Include ordinary TCP batches,
   connection commands and ticks in the rule. Prove that one complete
   batch fits an empty queue under a valid configuration and that the driver
   can drain and retry at an admissible time.
   [RFC 8684 §§3.2, 3.6, 3.9](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.2) ·
   [RFC 9293 §3.10.7.1](https://www.rfc-editor.org/rfc/rfc9293.html#section-3.10.7.1)
2. Bound retained connection state. `Allowed.advertise` permits refreshing
   an Address ID with the same address. `act` appends a retry row for every
   call, while `drain` clears only output. Upsert the timer for a repeat of
   the same `(Address ID, address, optional port)`. Specify whether a port
   change supersedes the older retry or keeps it in separately bounded
   storage. Keep the existing emission and duplicate-ACK rules, and cancel
   only the matching advertisement on echo. The receive-side Address ID
   and address rule still permits refreshing the same address with a new
   port. Address removal also needs to retire the corresponding retry rows.
   The one-byte retransmission trace proves that `dispatch` appends to
   `sent` and `sentMappings` on every repeat with `includeMapping`. Make
   those histories describe live transmissions and their immutable
   coverage. Upsert exact repeats per path and range. Retain distinct
   subflow copies until the Data ACK and the relevant live TCP ACKs allow
   release. `release` currently drops the byte prefix but neither list.
   `recordMapping` deduplicates identical receive declarations, while
   `deliver` leaves `mappings` intact and `retire` leaves declarations of
   retired paths in both lists. Keep live retransmission coverage separate
   from any summary needed to anchor MP_FAIL or fallback. State a
   retirement predicate that preserves immutable bindings for sequence
   positions still eligible for input or retransmission. Bound the pending
   signals and endpoint/tuple policy history as well as mappings and sent
   data before sizing the Rust tables.
   [RFC 8684 §3.4.1](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.4.1) ·
   [RFC 8684 §§3.3.1, 3.3.2, 3.3.6](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.3) ·
   [RFC 8684 §3.7](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.7)
3. Specify capacity or caller provision for host incarnations, TCP sockets
   and key snapshots. A `HostReachable.start` currently needs only a
   reachable host and a seed from the service, regardless of the number of
   prior starts. Give `.start` and new-tuple `.socket` a slot reservation
   premise and define release for terminal incarnations and TCP sockets
   after their pending effects have been consumed. Refresh snapshots from
   the admitted live incarnations outside the recipient slot. State which
   snapshots the incarnation constructor and `.liveKeys` accept, and relate
   the count to the host capacity. Preserve current-key and tuple ownership
   invariants and the driver-visible identity of remaining slots.
   [RFC 8684 §§3.1–3.2](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.1) ·
   [RFC 9293 §3.4](https://www.rfc-editor.org/rfc/rfc9293.html#section-3.4)
4. Fix `mappingFits` for finite DSS on a segment with empty data. The
   model currently accepts an empty ACK at SSN 2 with a finite non-FIN
   declaration starting at SSN 1 and length 4. Require nonempty TCP data
   in the ordinary overlap branch. Keep the standalone DATA_FIN case
   with SSN 0 and Data-Level Length 1 and the separate infinite-mapping
   path. Recheck mapping acceptance and the wire conformance proofs.
   [RFC 8684 §§3.3.1, 3.3.3, 3.7](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.3.1)
5. Build the full incarnation and host state with stable physical slots,
   separately represented spec list order and owned payload ranges. Keep TCP
   generic and bind its validated arrival, signaling duplicate ACK, initial
   socket, transmit and progress contracts. Use core `TimerTable` for
   connection, subflow and address retries. Prove the full-state relation,
   Starts, every two-sided step, Holds/Room/Wake and the top theorem.
   Exercise handshake, JOIN, data/reinjection, fallback, timers and capacity
   with translated witnesses. Benchmark full queues and populated slots.

## Coverage

The crate implements DSS primitives and checks parsed and overlapping
mappings. Whole incarnation steps, the full-state relation, Starts,
Holds/Room/Wake and the top refinement are open. The missing incarnation inputs are
`liveKeys`, `listen`, `open`, `packet`, `send`, `dispatch`, `join`,
`receive`, `close`, `fastClose`, `advertise`, `remove`, `priority`,
`handshakeAckError`, `tcpRto`, `tcpProgress`, `recoverSingle`,
`addressInvalid`, `failed`, `pathClosed`, `tick`, and `drain`.
The missing host inputs are `start`, `socket`, `tcp`, `input`, and
`drain`. The general host capacity theorem is a spec result. The DSS
proofs concern the translated functions.

## Proofs and checks

- `MptcpRustProofs.resolve_spec` proves that translated `resolve` returns
  the spec's relative offset for either wire width, given the key's IDSN
  and any representable reference.
- `MptcpRustProofs.checksum_spec` proves that translated `checksum`
  returns the exact spec checksum for any pseudo-header and payload slice.
  `MptcpRustProofs.checksum_valid_spec` proves that translated validation
  returns the spec's verdict for every 16-bit field.
- `MptcpRustProofs.check_mapping_spec` proves the combined function returns
  the spec's lifted offset and optional checksum verdict at the key's full
  wire residue for every parsed mapping and payload slice.
- `MptcpRustProofs.Mapping.compatible_spec` proves translated `compatible`
  always returns a Boolean and returns true exactly when the spec's
  `Compatible` condition holds on the two declaration views. It applies to
  all machine-representable declarations without an endpoint bound or an
  assumption about the order of the two rows.
- `MptcpRustProofs.Mapping.empty_segment_mapping_fits` evaluates the spec
  fit check on the empty finite non-FIN ACK described above and proves the
  result is true for any tuple.
- `MptcpRustProofs.Witness.short_mapping_received` runs the translated
  parser and `check_mapping` on a short mapping spanning a 32-bit wrap
  with an odd payload and DATA_FIN. It returns offset 19 and accepts the
  checksum. `corrupt_mapping_rejected` runs the same path with one altered
  data octet and rejects the checksum. Both witnesses exercise the DSS
  subroutine and the Aeneas translation. `decoded_mapping_immutable`
  feeds the same wire option into the translated parser, DSN lift and
  overlap check. The two common bytes agree with the long declaration
  starting at DSN 20, and the check returns false if that declaration
  starts at DSN 21. The capacity traces execute the Lean model.
- The spec-facing proof files use legacy imports because Lean rejects a
  `module` importing the existing legacy `MptcpEngineSpec`.
  The translation and its arithmetic and checksum proof modules use
  the module system.
- Rust tests passed for the engine (seven) and codec (four). Formatting
  and documentation passed. Engine Clippy on all targets and codec
  library Clippy passed with `--no-deps -- -D warnings`. Dependency
  linting fails on existing core lints, and codec test linting fails on
  two closures in the shared `codec/tests/drive/mod.rs`. Aeneas generation
  and the freshness check passed for both crates.

The default Lean build passed with `--wfail` after the final main merge.
The verification gate passed for both packages and records this worktree
at `fd7bf3abbd`. The engine translation has zero declarations without
bodies. The codec has two existing declarations without bodies, and zero
audited theorems depend on them.
[Gate record](../engine-mptcp-target/verify-runs/1795008509861800766.json)

The new workspace member causes Cargo to add a local package entry
to its lockfile. The lockfile entry is outside the requested edit
scope. A fresh checkout needs one unlocked Cargo invocation before
running commands with `--locked`.

## DSS measurements

`cargo bench -p fictionet-engine-mptcp --bench dss` on a Ryzen 9 9900X,
pinned to logical CPU 22. These are primitive benchmarks. The checksum
feeds the shared codec a 1,460-byte slice. The combined mapping check uses a
32-bit DSN crossing a wrap and includes DATA_FIN in the wire length. The
overlap benchmark cycles over 32 populated pairs of 1,460-byte
declarations on the same path, with two conflicting pairs. Each operation
compares one pair of rows. The codec sequence field is 16 bytes, the
parsed mapping is 32 bytes and the lifted declaration is 48 bytes.

| Operation | ns/op | Instructions/op | Steady-state allocations/op |
| --- | ---: | ---: | ---: |
| Driver baseline | 0.46 | 6 | 0 |
| Short DSN lift | 1.36 | 35 | 0 |
| DSS checksum, 1,460 bytes | 372.85 | 6,628 | 0 |
| DSS mapping check, 1,460 bytes and DATA_FIN | 367.71 | 6,671 | 0 |
| Compare overlapping declarations | 2.97 | 65 | 0 |

Times are medians of five runs of one million iterations. Instruction counts include
the loop and use the difference between 100,000 and 2,000,000 iterations
under `perf stat -e instructions:u`, three repeats per count.
Separate glibc `libmemusage` runs reported the same 10 malloc, three
realloc and one calloc calls at both iteration counts for every workload.

## Implementation commits

- `67df7ccc4d` makes the codec's DSS parser executable in translation.
- `1fcb8149f2` adds the engine crate, DSS arithmetic, and the host queue counterexample.
- `61c5d2dfa4` checks parsed mappings and runs the translated codec witnesses through the new function.
- `a20318b79b` proves the unbounded retry rows with output drained.
- `b9bf45508f` implements and verifies immutable DSS mapping comparisons.
- `98750d89d7` proves host slot growth and drained retransmission history
  growth, and demonstrates the empty-ACK fit issue in the spec.
