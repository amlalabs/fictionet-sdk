# MPTCP Rust engine handoff

Worktree `engine-mptcp`, branch `rebuild/engine-mptcp`. Main at
`e186a5e884` was merged as `4fd7022a5f`. `rebuild/deepfix-mptcp` at
`ebdcb0ec0c` is already an ancestor.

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
   `dispatch` appends to `sent` and `sentMappings` even for a repeat with
   `includeMapping`. `release` drops the byte prefix but neither list.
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
   and key snapshots. `Parts.hostOf.start` and `Interface.Obligations.start`
   currently accept arbitrary invocation counts and arbitrary live-key lists,
   respectively. Provide a defined retirement point for reusable socket
   slots. Preserve current-key and tuple ownership invariants.
   [RFC 8684 §§3.1–3.2](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.1) ·
   [RFC 9293 §3.4](https://www.rfc-editor.org/rfc/rfc9293.html#section-3.4)
4. Build the full incarnation and host state with stable physical slots,
   separately represented spec list order and owned payload ranges. Keep TCP
   generic and bind its validated arrival, signaling duplicate ACK, initial
   socket, transmit and progress contracts. Use core `TimerTable` for
   connection, subflow and address retries. Prove the full-state relation,
   Starts, every two-sided step, Holds/Room/Wake and the top theorem.
   Exercise handshake, JOIN, data/reinjection, fallback, timers and capacity
   with translated witnesses. Benchmark full queues and populated slots.

## Coverage

The crate implements DSS primitives and checks a parsed mapping. Whole
incarnation steps, the full-state relation, Starts, Holds/Room/Wake and
the top refinement are open. The missing incarnation inputs are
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
- `MptcpRustProofs.Witness.short_mapping_received` runs the translated
  parser and `check_mapping` on a short mapping spanning a 32-bit wrap
  with an odd payload and DATA_FIN. It returns offset 19 and accepts the
  checksum. `corrupt_mapping_rejected` runs the same path with one altered
  data octet and rejects the checksum. Both witnesses exercise the DSS
  subroutine and the Aeneas translation. The capacity traces execute the
  Lean model.
- The spec-facing proof files use legacy imports because Lean rejects a
  `module` importing the existing legacy `MptcpEngineSpec`.
  The translation and its arithmetic and checksum proof modules use
  the module system.
- Rust tests passed for the engine (six) and codec (four).
  Formatting, engine Clippy on all targets and codec library Clippy passed
  with `--no-deps -- -D warnings`. Dependency linting fails on existing
  core lints, and codec test linting fails on two closures in the shared
  `codec/tests/drive/mod.rs`. Documentation and both Aeneas translations
  built. The translation freshness check passed for the engine and codec.

The default Lean build passed with `--wfail`. The main gate passed for
both verification packages, and its record identifies this worktree and
the verified mapping and capacity changes. The engine translation has
zero declarations without bodies. The codec has two existing declarations
without bodies, and zero audited theorems depend on them.
[Gate record](../engine-mptcp-target/verify-runs/1795006064756425978.json)

The new workspace member causes Cargo to add a local package entry
to its lockfile. The lockfile entry is outside the requested edit
scope. A fresh checkout needs one unlocked Cargo invocation before
running commands with `--locked`.

## DSS measurements

`cargo bench -p fictionet-engine-mptcp --bench dss` on a Ryzen 9 9900X,
pinned to logical CPU 22. These are primitive benchmarks. The checksum
feeds the shared codec a 1,460-byte slice. The combined mapping check uses a
32-bit DSN crossing a wrap and includes DATA_FIN in the wire length. The
codec's sequence field is 16 bytes and its parsed mapping is 32 bytes.

| Operation | ns/op | Instructions/op | Steady-state allocations/op |
| --- | ---: | ---: | ---: |
| Driver baseline | 0.32 | 6 | 0 |
| Short DSN lift | 1.47 | 33 | 0 |
| DSS checksum, 1,460 bytes | 376.06 | 6,628 | 0 |
| DSS mapping check, 1,460 bytes and DATA_FIN | 381.47 | 6,670 | 0 |

Times are from one million iterations. Instruction counts include
the loop and use the difference between 100,000 and 2,000,000 iterations
under `perf stat -e instructions:u`, three repeats per count.
Separate glibc `libmemusage` runs reported the same 10 malloc, three
realloc and one calloc calls at both iteration counts for every workload.

## Implementation commits

- `67df7ccc4d` makes the codec's DSS parser executable in translation.
- `1fcb8149f2` adds the engine crate, DSS arithmetic, and the host queue counterexample.
- `61c5d2dfa4` checks parsed mappings and runs the translated codec witnesses through the new function.
- `a20318b79b` proves the unbounded retry rows with output drained.
