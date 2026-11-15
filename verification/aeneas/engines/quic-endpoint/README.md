# QUIC endpoint

No endpoint files existed to delete. No deletion commit was made. The two
existing source files changed only to declare the new modules. No dependencies
or lock entries changed.

The implementation is a server endpoint over one UDP socket, with eight-byte
local connection identifiers. It retains a bounded table of connections,
pending decisions, Retry challenges and control requests. Each connection has
one receive place and one send place. Full places drop and count. There is no
output queue: pulls make their outputs from table state. Each neighbor has its
own polling cursor so alternating neighbors cannot starve a connection.

Payload buffers move as `Piece<B>` without cloning. The connection machines
remain in the world. The table contains their identities and endpoint state.
The timer store, bytes, randomness, Retry AEAD and reset PRF are parameters.
The Retry AEAD parameter must implement the RFC AES-128-GCM algorithm; the hash
parameter supplies the keyed reset PRF. Restart requires a fresh reset secret.

Retry challenges use unpredictable tokens tied to the retained peer, source
identifier, destination identifier and version. They expire with the bounded
request table. Returning a token from a different path does not validate it.
A returned token can produce one application question. Accept and reject
require an offered, live question; late and duplicate answers do nothing.

Locally issued identifiers take precedence over original Initial aliases.
Retired local identifiers cannot become aliases for new connections. Changing
the source identifier on a later Initial does not create another association.
Names and local identifiers come from an increasing cursor that refuses exhaustion.
The reuse control rewinds that actual cursor and demonstrates a late packet
reaching another connection lifetime.

Version negotiation echoes the invariant identifiers, including unknown-version
identifiers up to 255 bytes, and advertises versions one and two. Version-zero
packets never elicit negotiation. Retry type bits and integrity parameters use
the selected version. Stateless resets are shorter than their triggering
datagrams and use the advertised keyed token. Peer reset comparisons scan the
whole token, require its registered path, suppress sends and enter draining.

| Neighbor | Input | Output |
| --- | --- | --- |
| UDP | `SM<Network<B>>` | `Source<NetworkOutput<B>>` |
| Application | `SM<Command>` | `Source<Event>` |
| Connections in the world | `SM<ConnectionInput<B>>` | `Source<ConnectionOutput<B>>` |

Public names added:

- `fictionet_engines::quic_endpoint`.
- `Conn(pub u64)`; `Peer { address, port }`.
- `Error::{Capacity, Encoding, Crypto, Exhausted}`.
- `Id`, `Id::new`, `Id::bytes`; the representation is private.
- `Settings { capacity, request_timeout, draining_period, retry }`.
- `Datagram<B> { peer, bytes }`.
- `Network<B>::Datagram`.
- `NetworkOutput<B>::Datagram` and `Control { peer, bytes, length }`.
- `Command::{Accept, Reject}`, each with `conn`.
- `Event::Request { conn, peer, version, local_id, peer_id, original_id,
  initial_id, retried, reset_token }`.
- `ConnectionInput<B>::Send { conn, datagram }`,
  `ResetToken { conn, peer, token }`, `Undecryptable { conn, datagram }`,
  and `Closed { conn }`.
- `ConnectionOutput<B>::Datagram { conn, datagram }` and `Reset { conn }`.
- `Endpoint<B, A, H, R, T>`, `Endpoint::new`, `Endpoint::dropped`.
- `fictionet_protocols::quic::route`, `Route { first, version, destination,
  source, token, end }`, `ReadRoute`, and `ReadRoute::new`.

The routing parser was needed because the existing packet parser checks
reserved bits after header protection has been removed. Routing happens before
that removal. The new parser retains only values and spans, stops before
protected packet numbers, and implements the existing `SM`, `Source` and
`Parse` traits. No existing parser was changed.

The specification follows RFC 8999 section 5, RFC 9000 sections 5.1, 5.2, 6,
8.1, 10.3 and 17.2, and RFC 9369. Its phases are vacant, Retry ready, awaiting
token, awaiting decision, active, draining, negotiation ready and reset ready.
It specifies fresh admission, challenge emission, timely token validation,
one offered accept or reject, expiration, routing and delivery, sending, reset
token registration, draining, removal, version negotiation, and shrinking
stateless reset replies. A ghost issued-identifier history retains ownership
after live table entries disappear. `Refines`, `ReceiveRefinement`,
`RoutesToOneConnection`, and `NeverRebinds` are remaining complete-engine targets.

Theorems checked against the translation of the complete endpoint module:

- Every call to the phase transition function terminates and follows a permitted
  specification edge, for every phase and signal.
- Draining can remain draining or become vacant; it cannot reactivate.
- Every name reservation terminates. It either returns the current name and
  its successor, or reports exhaustion at the maximum without wrapping.
- Successful reservations advance exactly once.
- A finite reservation history has a monotone cursor and strictly increasing
  names; no name repeats when the cursor is threaded through that history.

The separate specification theorem proves that adding a fresh binding preserves
the history's unique identifier owner.

Not proved:

- Complete `SM` and `Source` refinement, including the guards and direct table
  assignments around the phase function.
- Preservation of routing uniqueness and identifier ownership through arbitrary
  complete endpoint histories. The reservation theorem alone does not establish
  that connection and control operations always thread its cursor correctly.
- Parser correctness, byte-span ownership, buffer bounds, timer behavior,
  fairness, drop accounting, reset detection or control emission for arbitrary
  complete endpoint histories.
- The generic buffer, timer, random, AEAD or hash implementation laws, and
  cryptographic security or timing behavior of compiled code.
- End-to-end connection interoperability and performance bounds.

The checked translation is `FictionetEngines.lean`. Every endpoint function,
including all three input and output implementations, is translated together
from the actual engine crate root. There are no excluded endpoint functions or
opaque declarations for Fictionet code. The extracted opaque declarations are
Rust `core` and `alloc` items. The checked phase and reservation proofs do not
assume laws about those opaque declarations; they use the scalar library's
checked-add theorem. Cryptographic and timer neighbors remain generic traits.

No new translation script was added while the permission question was pending.
These are the commands used for whole-source translation, from the repository
root. Cargo and both translators use the required memory scope. Dependency
builds retain MIR so that the actual parser and core bodies are available.

```bash
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-quic-endpoint-target
charon=/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon
aeneas=/home/souvik/tools/aeneas/bin/aeneas
proof=verification/aeneas/engines/quic-endpoint
sysroot=$("$charon" print-sysroot)
RUSTUP_TOOLCHAIN=nightly-2026-09-17 \
RUSTFLAGS="--sysroot $sysroot -Zalways-encode-mir -Zmir-opt-level=0" \
  systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  cargo build -p fictionet-engines --target x86_64-unknown-linux-gnu
deps=()
for dir in "$CARGO_TARGET_DIR"/x86_64-unknown-linux-gnu/debug/build/*/*/out \
           "$CARGO_TARGET_DIR"/debug/build/*/*/out; do
  deps+=(-L "dependency=$dir")
done
for crate in fictionet_core fictionet_codec fictionet_protocols fictionet_crypto fictionet_quic smoltcp; do
  selected=
  for meta in "$CARGO_TARGET_DIR"/x86_64-unknown-linux-gnu/debug/build/*/*/out/lib"$crate"-*.rmeta; do
    if [[ -z "$selected" || "$meta" -nt "$selected" ]]; then selected=$meta; fi
  done
  deps+=(--extern "$crate=$selected")
done
mkdir -p "$proof/.lake"
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  "$charon" rustc --preset=aeneas --error-on-warnings \
  --start-from crate::quic_endpoint \
  --include fictionet_core --include fictionet_codec \
  --include fictionet_crypto --include fictionet_protocols \
  --dest-file "$proof/.lake/fictionet_engines.llbc" -- \
  --crate-name fictionet_engines --crate-type lib --edition=2024 \
  engines/src/lib.rs "${deps[@]}"
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  "$aeneas" -backend lean -no-progress-bar -sequential -warnings-as-errors \
  -abort-on-error -filter-trait-methods -dest "$proof" "$proof/.lake/fictionet_engines.llbc"
(cd "$proof" && lake build)
```

What did not fit:

- The connection engine on this branch hardcodes version one, eight-byte peer
  and initial identifiers, and has no transport-parameter boundary. The endpoint
  handles version-two routing and controls, but cannot provide an end-to-end
  version-two connection through that engine. It also cannot pass its accepted
  general peer identifiers directly into that engine's fixed arrays.
- The endpoint outputs `Piece<B>` as required by the buffer decision; the
  connection engine takes a mutable whole `B`. `Piece` has no consuming buffer
  extraction or mutable range interface. No adapter or copying path was added.
- Active client opens and client Retry or version-negotiation restarts are not
  implemented by this server interface.
- The required repository translation script is absent. The complete translation
  was run directly with the recorded commands; adding a script was asked about
  under `AGENTS.md` and no answer had arrived.

The only failing behavior test during development exposed starvation from the
shared polling cursor. The implementation was fixed and the assertion retained.
No test was loosened, skipped or delayed. Compilation and translation failures
were corrected in the source or command setup, without a partial translation.
Clippy still reports the large inline control-packet enum, plus existing warnings
in other lanes. No benchmark measurements or independent QUIC endpoint exchange
were run; the benchmark target was compiled.

Final validation output excerpts, with the required scope and target directory
on every Cargo invocation:

```text
cargo fmt -p fictionet-engines -- --config reorder_modules=false
[exit 0, no output]

cargo test -p fictionet-engines
test result: ok. 127 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.02s
   Doc-tests fictionet_engines
running 0 tests
test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

cargo clippy -p fictionet-engines --all-targets --no-deps
warning: `fictionet-engines` (lib) generated 6 warnings (run `cargo clippy --fix --lib -p fictionet-engines -- --no-deps` to apply 2 suggestions)
warning: `fictionet-engines` (lib test) generated 6 warnings (6 duplicates)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.32s

cargo doc -p fictionet-engines --no-deps
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.26s
   Generated /home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-quic-endpoint-target/doc/fictionet_engines/index.html

cargo bench -p fictionet-engines --no-run
    Finished `bench` profile [optimized] target(s) in 2.00s
  Executable benches src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-quic-endpoint-target/release/deps/fictionet_engines-72b57c11ebed9c11)

Charon whole endpoint extraction
[exit 0, no output]

Aeneas whole endpoint translation
[Info ] Generated: verification/aeneas/engines/quic-endpoint/FictionetEngines.lean
[Warn ] The crate contains extracted external, unknown definitions: we advise using the option -split-files to allow manually providing these definitions in separate files.
[Info ] Total execution time: 26.679042 seconds

lake build
✔ [3593/3597] Built Spec (1.1s)
✔ [3595/3597] Built Proofs (1.4s)
Build completed successfully (3597 jobs).
```

The Cargo commands also report the existing unused `PEM_DASHES` constant in
`protocols/src/x509.rs`. Clippy's other existing warnings are in SSH and Modbus;
the endpoint warning is the large `NetworkOutput` control variant. The warning
was left visible, without adding a lint exception or allocation.

Earlier command failures were a mistaken parser-view field access, incomplete
dependency search paths during extraction, borrowed-loop and iterator shapes
unsupported by Aeneas, mutable-reference combinators producing ill-typed Lean,
and incomplete proof tactics. These were corrected before the final builds.
The behavior regression failed with:

```text
test quic_endpoint::tests::each_neighbor_makes_progress_when_both_connections_stay_ready ... FAILED
assertion failed: receive_first && receive_second && send_first && send_second
test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 124 filtered out; finished in 0.00s
```
