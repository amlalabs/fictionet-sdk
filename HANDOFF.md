# MPTCP Rust engine handoff

Worktree `engine-mptcp`, branch `rebuild/engine-mptcp`, based on main at
`46552cffa1`.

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

## Open in order

1. Amend host admission with room for a lower step's complete effect
   batch. For the unknown-token JOIN case the reservation is exactly
   one effect. When room is unavailable, leave the arrival with its
   source, leave the host unchanged, and let the driver drain and retry
   it. The admitted arrival still produces the required RST with
   MP_TCPRST. Apply the same rule to complete batches for ordinary TCP,
   connection commands and ticks, and prove drain enables blocked work.
   [RFC 8684 §§3.2, 3.6, 3.9](https://www.rfc-editor.org/rfc/rfc8684.html#section-3.2) ·
   [RFC 9293 §3.10.7.1](https://www.rfc-editor.org/rfc/rfc9293.html#section-3.10.7.1)
2. Bound retained connection state. `Allowed.advertise` permits refreshing
   an Address ID with the same address. `act` appends a retry row for every
   call, while `drain` clears only output. Make retry state unique by the
   advertised identity, with a configured admission limit if distinct
   outstanding identities can fill it. Preserve the immediate send,
   matching echo semantics and the permitted refresh on a port change.
   `dispatch` also appends every requested `sentMappings` entry, including
   exact repeats with `includeMapping`, and `release` leaves the list
   intact. Track live retransmission coverage independently of historical
   declarations. State a retirement predicate that preserves immutable
   bindings for TCP sequence positions still eligible for input or
   retransmission, including MP_FAIL and fallback. Derive storage bounds
   for every retained row before adding fixed capacities.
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

The crate implements DSS primitives. The missing incarnation inputs are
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
- `MptcpRustProofs.Witness.short_mapping_received` runs the translated
  parser, DSN lift and checksum check on a short mapping spanning a
  32-bit wrap with an odd payload and DATA_FIN. It returns offset 19
  and accepts the checksum. `corrupt_mapping_rejected` runs the same
  path with one altered data octet and rejects the checksum. Both
  witness theorems and the spec-facing proofs use only standard Lean
  axioms.
- The spec-facing proof files use legacy imports because Lean rejects a
  `module` importing the existing legacy `MptcpEngineSpec`.
  The translation and its arithmetic and checksum proof modules use
  the module system.
- Rust tests passed for the engine (five) and codec (four).
  Formatting and engine Clippy with `--no-deps -- -D warnings` passed.
  Running Clippy without `--no-deps` stops at existing core lints.
  Engine documentation and both Aeneas translations built. The
  translation freshness check passed for the engine and codec.

The codec change is committed as `67df7ccc4d`. The default Lean build
passed with `--wfail`. The main gate passed for both verification packages
and the record confirmed this worktree. The engine translation has zero
declarations without bodies. The codec has two existing declarations
without bodies, and zero audited theorems depend on them.
[Gate record](../engine-mptcp-target/verify-runs/1795004072934489313.json)

The new workspace member causes Cargo to add a local package entry
to its lockfile. The lockfile entry is outside the requested edit
scope. A fresh checkout needs one unlocked Cargo invocation before
running commands with `--locked`.

## DSS measurements

`cargo bench -p fictionet-engine-mptcp --bench dss` on a Ryzen 9 9900X,
pinned to logical CPU 22. These are primitive benchmarks. The checksum
feeds the shared codec a 1,460-byte slice. The short lift crosses a low
32-bit wrap. The codec's sequence field is 16 bytes.

| Operation | ns/op | Instructions/op | Steady-state allocations/op |
| --- | ---: | ---: | ---: |
| Driver baseline | 0.36 | 6 | 0 |
| Short DSN lift | 1.42 | 32 | 0 |
| DSS checksum, 1,460 bytes | 396.09 | 6,628 | 0 |

Times are from one million iterations. Instruction counts include
the loop and use the difference between 100,000 and 2,000,000 iterations
under `perf stat -e instructions:u`, three repeats per count.
Separate glibc `libmemusage` runs reported the same 10 malloc, three
realloc and one calloc calls at both iteration counts for every workload.
