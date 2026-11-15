Files deleted: none, zero lines. This checkout had no Modbus engine or devices directory. There was no deletion to commit.

Files written or modified, with final line counts:

| File | Lines | Change |
| --- | ---: | --- |
| engines/src/modbus.rs | 609 | New engine |
| engines/src/modbus/tests.rs | 416 | New behavior properties |
| engines/src/lib.rs | 9 | Add the module declaration |
| engines/Cargo.toml | 21 | Add rmodbus as a development dependency |
| Cargo.lock | 3083 | Add the engine's dependency edge to the already locked rmodbus |
| verification/aeneas/engines/modbus/ModbusEngine.lean | 118 | Aeneas output from the actual Rust guard functions |
| verification/aeneas/engines/modbus/Spec.lean | 260 | Independent protocol specification and refinement obligations |
| verification/aeneas/engines/modbus/Proofs.lean | 115 | Checked theorems |
| verification/aeneas/engines/modbus/lakefile.lean | 12 | Proof library configuration |
| verification/aeneas/engines/modbus/lean-toolchain | 1 | Lean version |
| verification/aeneas/engines/modbus/README.md | 227 | This report |

The only changes outside the engine implementation and its proof directory are the permitted module declaration and dependency files. No parser changes were needed. The engine reuses the existing Frame, Request and Response parsers.

Public Rust names added:

- Module `modbus`.
- `Packet`, an owned `Piece<[u8; 260]>`.
- `Error`, with `Protocol(wire::Error)`, `Busy` and `Closed`; conversion from `wire::Error`.
- `ClientInput<B>`, with `Request(Piece<B>)`, `Bytes(Piece<B>)` and `Close`.
- `ClientOutput`, with `Send(Packet)`, `Reply(Packet)`, `Rejected(Error)` and `Closed(Error)`.
- `ServerInput<B>`, with `Bytes(Piece<B>)` and `Close`.
- `Client<B>`, `Client::new`, its `Default`, `SM<ClientInput<B>>` and `Source<ClientOutput>` implementations.
- `Server<B, N>`, `Server::new`, its `Default`, `SM<ServerInput<B>>` and `Source<Result<Packet, Error>>` implementations; public process-image fields `coils`, `discrete_inputs`, `holding_registers` and `input_registers`.

Each machine represents one established TCP connection. Storage is bounded; stepping does not allocate. Incoming buffers are generic and held in Piece without requiring Clone. One client transaction and one output may be pending. TCP connection management and deadlines belong to the world; the engine does not own a TCP machine or timers. A server parses each request once. Supported functions are reads of coils, discrete inputs, holding registers and input registers, single coil and register writes, and multiple coil and register writes. Other server functions receive Illegal Function.

The specification uses the [Modbus Application Protocol V1.1b3](https://www.modbus.org/file/secure/modbusprotocolspecification.pdf), sections 4, 6.1 through 6.6, 6.11, 6.12 and 7, and the [Messaging on TCP/IP Implementation Guide V1.0b](https://www.modbus.org/file/secure/messagingimplementationguide.pdf), sections 3.1 and 4.4.

Specification states and transitions:

- Receiver: collecting bytes, a complete frame with retained suffix, or closed. A possible incomplete prefix accumulates; a valid MBAP frame separates from its suffix; an impossible prefix closes; delivering a frame resumes with its retained suffix.
- Client: idle, sending a request, waiting for its response, holding a confirmation, or closed. Submission validates a supported request; transmission starts waiting; a matching response becomes a confirmation; unrelated or malformed responses leave the transaction pending; delivery returns to idle. Busy submissions are rejected. Incoming framing errors and connection close terminate the machine. Backpressure permits stuttering.
- Server: ready with a process image, holding a response with the resulting image, or closed. Receiving a valid request reads or changes the selected address space. Invalid quantities, values, addresses and unsupported functions generate exceptions without writes. Malformed PDUs generate an exception without writes; malformed MBAP headers close. Sending the response returns to ready.

The semantic specification defines `Header`, `Header.Valid`, `Framing`, `ReceiveState`, `ReceiveEvent`, `CanFrame`, `ReceiveTransition`, `Request`, `supported`, `quantityValid`, `valuesValid`, `requestError`, `Image`, `Payload`, `Response`, `exceptionFunction`, `headerMatches`, `responseMatches`, `bitBytes`, `updateCells`, `applyWrite`, `normalResponse`, `execute`, `ClientState`, `ClientEvent`, `ClientTransition`, `ServerState`, `ServerEvent`, `ServerTransition`, `Phase`, `Event` and `Allowed`, including their declared fields and constructors. `ClientRefinement`, `ServerRefinement` and `FramingRefinement` state the remaining implementation obligations. They are definitions of propositions, with no claimed proofs.

Theorems over the Aeneas translation of the Rust:

| Theorem | Plain statement |
| --- | --- |
| phase_refines | Every successful phase transition is allowed by the protocol phase specification. |
| phase_total | Every phase and event has a terminating result, including rejected transitions. |
| closed_absorbing | A closed phase cannot transition to another phase. |
| header_matches | Header acceptance is exactly transaction equality, unit equality, and normal or exception function equality. |
| header_refines | Every accepted header satisfies the independent specification's header relation. |
| write_matches | A write echo is accepted exactly when its address and value or quantity match the pending write. |
| wrong_unit_rejected | A matching transaction cannot authorize a response from another unit. |
| wrong_address_rejected | A matching write value cannot authorize another address. |
| id_only_control | Transaction equality accepts a wrong-unit control that the actual header matcher rejects. |

Additional theorems over the independent specification:

| Theorem | Plain statement |
| --- | --- |
| rejected_request_preserves_image | Rejected requests preserve the entire process image. |
| server_preserves_transaction_and_unit | Every specified server response preserves the request's transaction and unit. |
| write_preserves_other_addresses | A specified write leaves every address outside its interval unchanged. |
| framed_size_bound | A specified complete ADU contains between eight and 260 bytes. |
| framing_preserves_suffix | The input is exactly the emitted frame followed by the retained suffix. |

`Proofs.phase`, `Proofs.event` and `Proofs.requestView` are the representation maps used by those statements. The generated library exposes the translated Phase, Event and Pending types and the advance, matches_header and matches_write functions. There are no admitted proofs or added axioms.

Command outputs follow. All cargo invocations used the requested target directory and systemd memory scope. Final validation commands all exited successfully.

`CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-modbus-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo fmt -p fictionet-engines`

Exit status: 0.

No output.

`CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-modbus-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo test -p fictionet-engines`

Exit status: 0.

```text
warning: constant `PEM_DASHES` is never used
    --> protocols/src/x509.rs:1734:7
     |
1734 | const PEM_DASHES: &[u8] = b"-----";
     |       ^^^^^^^^^^
     |
     = note: `#[warn(dead_code)]` (part of `#[warn(unused)]`) on by default

warning: `fictionet-protocols` (lib) generated 1 warning
   Compiling fictionet-engines v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-modbus/engines)
    Finished `test` profile [optimized + debuginfo] target(s) in 0.32s
     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-modbus-target/debug/deps/fictionet_engines-70d12203edab3b78)

running 7 tests
test modbus::tests::invalid_requests_do_not_mutate_storage_and_bad_headers_close ... ok
test modbus::tests::read_confirmations_require_the_requested_count_and_zero_padding ... ok
test modbus::tests::independent_client_and_server_preserve_the_process_image ... ok
test modbus::tests::tcp_cuts_and_coalescing_preserve_transactions_and_backpressure ... ok
test modbus::tests::client_confirmation_is_independent_of_tcp_piece_boundaries ... ok
test modbus::tests::same_transaction_does_not_authorize_an_unrelated_write_response ... ok
test modbus::tests::read_limits_preserve_bit_order_register_order_and_padding ... ok

test result: ok. 7 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

   Doc-tests fictionet_engines

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

`CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-modbus-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo clippy -p fictionet-engines --all-targets --no-deps -- -D warnings`

Exit status: 0.

```text
warning: constant `PEM_DASHES` is never used
    --> protocols/src/x509.rs:1734:7
     |
1734 | const PEM_DASHES: &[u8] = b"-----";
     |       ^^^^^^^^^^
     |
     = note: `#[warn(dead_code)]` (part of `#[warn(unused)]`) on by default

warning: `fictionet-protocols` (lib) generated 1 warning
    Checking fictionet-engines v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-modbus/engines)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.09s
```

`CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-modbus-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo doc -p fictionet-engines --no-deps`

Exit status: 0.

```text
warning: constant `PEM_DASHES` is never used
    --> protocols/src/x509.rs:1734:7
     |
1734 | const PEM_DASHES: &[u8] = b"-----";
     |       ^^^^^^^^^^
     |
     = note: `#[warn(dead_code)]` (part of `#[warn(unused)]`) on by default

warning: `fictionet-protocols` (lib) generated 1 warning
 Documenting fictionet-engines v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-modbus/engines)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.13s
   Generated /home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-modbus-target/doc/fictionet_engines/index.html
```

`CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-modbus-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo bench -p fictionet-engines`

Exit status: 0.

```text
warning: constant `PEM_DASHES` is never used
    --> protocols/src/x509.rs:1734:7
     |
1734 | const PEM_DASHES: &[u8] = b"-----";
     |       ^^^^^^^^^^
     |
     = note: `#[warn(dead_code)]` (part of `#[warn(unused)]`) on by default

warning: `fictionet-protocols` (lib) generated 1 warning
   Compiling fictionet-engines v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-modbus/engines)
    Finished `bench` profile [optimized] target(s) in 0.35s
     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-modbus-target/release/deps/fictionet_engines-51ca3c15133813f3)

running 7 tests
test modbus::tests::client_confirmation_is_independent_of_tcp_piece_boundaries ... ignored
test modbus::tests::independent_client_and_server_preserve_the_process_image ... ignored
test modbus::tests::invalid_requests_do_not_mutate_storage_and_bad_headers_close ... ignored
test modbus::tests::read_confirmations_require_the_requested_count_and_zero_padding ... ignored
test modbus::tests::read_limits_preserve_bit_order_register_order_and_padding ... ignored
test modbus::tests::same_transaction_does_not_authorize_an_unrelated_write_response ... ignored
test modbus::tests::tcp_cuts_and_coalescing_preserve_transactions_and_backpressure ... ignored

test result: ok. 0 passed; 0 failed; 7 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

`lake build`, from `verification/aeneas/engines/modbus`, exit status 0:

```text
✔ [3593/3597] Built Spec (955ms)
Build completed successfully (3597 jobs).
```

Charon extracted the full engine successfully. The full Aeneas invocation was:

```sh
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G /home/souvik/tools/aeneas/bin/aeneas -backend lean -loops-to-rec -impl-namespace -no-progress-bar -warnings-as-errors -abort-on-error -dest verification/aeneas/engines/modbus/.lake verification/aeneas/engines/modbus/.lake/modbus_full.llbc
```

It exited with status two. The diagnostic began:

```text
Detected groups of mixed mutually recursive definitions (such as a type mutually recursive with a function, or a function mutually recursive with a trait implementation):
```

The reported groups connect each generated layout's Layout implementation, Parse implementation and show method: Frame, Request, Object and Response. The dependent engine operations are client submission, response acceptance and server execution. No shared parser or translator code was changed to bypass this failure.

The successful translation uses these actual Rust roots: `crate::modbus::advance`, `crate::modbus::matches_header` and `crate::modbus::matches_write`. Charon used `--preset=aeneas --error-on-warnings`, the engine's real `engines/src/lib.rs`, and nightly-built core, codec and protocols metadata. Its successful extraction produced no output. The final Aeneas invocation used the same backend options and `verification/aeneas/engines/modbus/.lake/modbus_engine.llbc`, producing:

```text
[Info ] Imported: verification/aeneas/engines/modbus/.lake/modbus_engine.llbc
[Info ] Generated: verification/aeneas/engines/modbus/ModbusEngine.lean
[Info ] Total execution time: 0.207656 seconds
```

Earlier compilation attempts failed because I used the wrong generated parser field names and list iterator item type. I corrected the engine. Earlier Lean elaboration failed on reserved identifiers and proof tactics; I corrected the specification and proofs. An initial strict Clippy invocation rejected a redundant server output enum and nested conditionals; I simplified the output to Result and collapsed the conditionals. No behavioral assertion failed, and no test was loosened or skipped. The bench harness itself marks ordinary tests ignored in benchmark mode; all seven ran in cargo test. No benchmark functions exist, and no performance measurement was obtained.

Things that did not fit:

- No obsolete engine files existed, so no deletion-only commit could be made.
- Modbus is specified by its protocol documents rather than an engine RFC. The row's query-name criterion belongs to DNS. Modbus checks transaction, unit, function, read count and write echo. Read replies do not echo an address; the client cannot infer which address supplied an otherwise matching read response.
- Full Aeneas translation cannot handle the existing generated parser trait recursion described above.
- The existing unrelated PEM_DASHES warning remains in the protocol crate.

Left unproved:

- Full client SM and Source refinement, including the connection between parsing, the pending request and confirmation delivery.
- Full server SM and Source refinement, including process-image reads, atomic writes and exception handling.
- Receiver implementation refinement, segmentation invariance and byte serialization against the specification.
- Parser totality and all memory and arithmetic safety obligations for the complete Rust call graph.
- Protocol timeout behavior, TCP integration and performance bounds. No engine timeout or TCP integration was added.

The specification and explicit refinement obligations remain for those proofs. The seven Rust tests exercise interoperability in both directions with rmodbus, write effects, TCP cuts and coalescing, output backpressure, read limits, count and padding validation, malformed requests, fatal framing and the id-only control.
