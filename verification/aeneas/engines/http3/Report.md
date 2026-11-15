Files deleted: `protocols/src/qpack.rs`, 2,535 lines, in a deletion-only commit before rewriting it. The named old engine `web/httpd/http3.rs` was already absent on this branch. There was no old HTTP/3 engine to delete.

Files written or recreated:

| File | Lines |
| --- | ---: |
| engines/src/http3.rs | 1513 |
| engines/src/http3/tests.rs | 688 |
| protocols/src/qpack.rs | 2552 |
| verification/aeneas/engines/http3/Spec.lean | 134 |
| verification/aeneas/engines/http3/Statements.lean | 23 |
| verification/aeneas/engines/http3/lakefile.lean | 11 |
| verification/aeneas/engines/http3/lean-toolchain | 1 |
| verification/aeneas/engines/http3/Report.md | 138 |

`engines/src/lib.rs` has 24 lines; its only change is the HTTP/3 module declaration. No manifests or lockfiles changed. QPACK is the only source file changed outside the engine: its Huffman validation loop now records an error and exits the loop before returning it; its section emitter uses direct flag expressions; its text renderer uses matches instead of enum constructors as functions. Those changes address extraction failures.

The engine is the server named by the old httpd path. It consumes the real QUIC stream events and emits the real QUIC stream commands. These are its four implementations:

- `SM<quic_streams::Event<B>>`
- `SM<http3::Command<B>>`
- `Source<quic_streams::Command<B>>`
- `Source<http3::Event<B>>`

The application input is Answer, Write, Read, Finish or Reject. The application output is Request, Trailers, Writable, Data, End, Reset, Closed or Error. A pending request permits one answer and has a deadline. A reset remains charged to admission until QUIC reports closure. Reset is the application's terminal event for that name. Commands for a dead name have no effect. Incoming DATA stays in Piece buffers, with take used when a piece contains more than the credited body span. Per-stream receive and send buffers hold bytes; outputs are constructed from table state when pulled.

Public names added: module `http3`; trait `Bytes` and its `copy` method; structs `Settings`, `Field` and `Http3<B>`; `Http3::new`; enums `Command<B>` and `Event<B>` and the variants listed above. Settings exposes requests, pending, buffer and timeout. Field exposes name and value. There are no new public names in core, codec or protocols.

The RFC specification has request states headers, body, trailers, finished and resetting, plus open and closed connection states. Initial HEADERS starts the body; a subsequent HEADERS starts trailers; DATA is allowed only in the body; extension frames preserve the receiving state; FIN completes a body or trailers; cancellation enters resetting. Control streams require SETTINGS first and reject another SETTINGS. The connection relation includes admission, refusal, one answer, read credit, writes within credit, timeout cancellation and transport closure. These rules come from [RFC 9114](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1). The server advertises zero dynamic QPACK capacity and uses static and literal field representations, following [RFC 9204](https://www.rfc-editor.org/rfc/rfc9204.html#section-3.2.3).

The twelve HTTP/3 tests cover bounded admission and its immediate-close control, retained resets, every two-piece cut of a request/body/trailers sequence, read credit, independent progress when another writer stalls, framing reservations, over-credit writes, one answer, deadlines, dead commands, critical streams, frame ordering, static and Huffman QPACK, cancellation terminality, response lengths and peer field-section limits. One test exchanges a request and response through the actual QUIC stream engine by direct SM calls. The plan row names no independent implementation, so none was added.

Command output below is quoted from the final checks, with the repetitive individual test lines and lint diagnostics omitted where stated. All cargo invocations used CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http3-target.

```text
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo fmt -p fictionet-engines -- --config skip_children=true,reorder_modules=false
```

Exit zero, no output. The options prevent formatting unrelated engine files. The new engine, its tests and the rewritten parser were also formatted with rustfmt.

```text
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo test -p fictionet-engines

test result: ok. 158 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.02s

   Doc-tests fictionet_engines

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

The test build also emitted the existing unused PEM_DASHES warning in protocols/src/x509.rs. No behavioral assertion was weakened or removed.

```text
lake build

✔ [2/6] Built Spec (168ms)
✔ [4/6] Built Statements (94ms)
Build completed successfully (6 jobs).
```

This builds the RFC specification and unproved obligation predicates. There is no generated source translation or proved source theorem in this package.

```text
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo clippy -p fictionet-engines --all-targets

warning: `fictionet-engines` (lib test) generated 47 warnings (44 duplicates) (run `cargo clippy --fix --lib -p fictionet-engines --tests -- ` to apply 1 suggestion)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 1.84s
```

Exit zero with warnings, including nesting style suggestions in the new engine and diagnostics in existing modules. The displayed output is the end of the lint run.

```text
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo doc -p fictionet-engines --no-deps

 Documenting fictionet-engines v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http3/engines)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 1.32s
   Generated /home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http3-target/doc/fictionet_engines/index.html
```

The documentation build also emitted the same unused PEM_DASHES warning.

```text
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo bench -p fictionet-engines --lib -- --quiet

    Finished `bench` profile [optimized] target(s) in 6.66s
     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http3-target/release/deps/fictionet_engines-72b57c11ebed9c11)

running 158 tests
iiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiii 87/158
iiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiiii
test result: ok. 0 passed; 0 failed; 158 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

There are no registered benchmarks. Cargo's benchmark harness did not execute unit tests or measure throughput. No ignore attributes were added.

For extraction, the pinned Charon sysroot build was run through the same systemd cargo scope with nightly-2026-09-17, for the entire engine crate. Both the build with -Zalways-encode-mir and the build without it succeeded. One extraction attempt selected stale dependency metadata after switching flags and failed to compile with colliding StableCrateId values. Selecting the exact metadata artifacts from cargo's JSON build output corrected that invocation.

The final Charon extraction used engines/src/lib.rs, root crate::http3, and included fictionet_core, fictionet_codec, fictionet_protocols and core::option, with no exclusion arguments. It exited zero and produced the intermediate representation in .lake. Aeneas then failed, exiting two. Excerpts from its real output:

```text
/home/souvik/tools/aeneas/bin/aeneas -backend lean -no-progress-bar -warnings-as-errors -abort-on-error -filter-trait-methods -dest verification/aeneas/engines/http3 verification/aeneas/engines/http3/.lake/http3_engine.llbc

[Info ] Imported: verification/aeneas/engines/http3/.lake/http3_engine.llbc
[Error] Can't copy a mutable borrow
Source: '/rustc/library/core/src/option.rs', lines 1902:4-1902:45
[Error] Can't copy a mutable borrow
Source: 'core/src/timers.rs', lines 131:4-131:33
[Error] Inconsistent projection:
- pe: Generated_Expressions.PtrMetadata
Source: 'core/src/piece.rs', lines 16:18-16:38
[Error] Nested borrows are not supported yet
Source: 'engines/src/http3.rs', lines 915:24-919:25
[Error] Nested borrows are not supported yet
Source: 'engines/src/http3.rs', lines 1220:32-1226:33
[Error] Could not match the contexts
Source: 'engines/src/http3.rs', lines 574:7-574:56
```

ANSI color escapes and the long backtrace are omitted. No isolated source copy, reduced-module commit, opaque replacement for engine logic or handwritten implementation model was used. No Lean export was produced.

Anything that did not fit:

- Whole-source translation remains unsuccessful, including failures in the new engine's field/table borrows and in Piece, timers and parser dependencies. The source-translation requirement is unmet.
- There is no existing HTTP/3 engine translation script. Permission to add one was requested under AGENTS.md and was not received. No script was added; extraction commands were run directly.
- The QUIC stream command enum cannot close the connection. The engine emits Error with the HTTP/3 error code; the world must close the QUIC connection. The stream interface itself was not changed.
- This is the server from the httpd plan row. It does not implement a client or generate server pushes. QPACK dynamic capacity is zero.

Anything left:

- Theorems proved about translated code: none.
- Unproved: every transition refines the RFC specification.
- Unproved: the whole connection refines the connection relation.
- Unproved: admission refusal preserves every other live request.
- Unproved: resets retain their admission charge and cannot grow retained state.
- Unproved: read and write credit conservation and terminal-event ordering.
- Complete source extraction and instantiate the statements with that translation before attempting those proofs.
