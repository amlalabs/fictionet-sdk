Files deleted before replacement, in deletion-only commits:

| File | Deleted lines |
| --- | ---: |
| `protocols/src/http1.rs` | 1243 |
| `protocols/src/http1/emit.rs` | 296 |
| `protocols/src/hpack.rs` | 669 |
| `protocols/src/huffman.rs` | 316 |
| `protocols/src/prefix_int.rs` | 251 |
| `protocols/src/http2.rs` | 945 |
| `verification/aeneas/protocols/PrefixInt.lean` | 709 |
| `verification/aeneas/protocols/HttpProofs.lean` | 563 |
| `verification/aeneas/protocols/HttpProtocols.lean` | 1928 |
| `verification/aeneas/protocols/translate-http.sh` | 57 |
| `verification/aeneas/protocols/README.md` | 199 |

Files written:

| File | Written lines |
| --- | ---: |
| `protocols/src/http1.rs` | 1306 |
| `protocols/src/http1/emit.rs` | 317 |
| `protocols/src/hpack.rs` | 685 |
| `protocols/src/huffman.rs` | 322 |
| `protocols/src/prefix_int.rs` | 254 |
| `protocols/src/http2.rs` | 947 |
| `verification/aeneas/protocols/PrefixInt.lean` | 961 |
| `verification/aeneas/protocols/HttpProofs.lean` | 911 |
| `verification/aeneas/protocols/HttpProtocols.lean` | 8961 |
| `verification/aeneas/protocols/translate-http.sh` | 93 |
| `verification/aeneas/protocols/README.md` | 201 |

`HttpProtocols.lean` is unedited Aeneas output from the real Rust source.
The Rust changes replace translation failures involving iterator callbacks,
nested borrows, early loop returns, checked arithmetic combinators and
mutable branch results. Tests and public Rust interfaces are unchanged.
The translation reads the Cargo compiler artifacts actually selected by
the build, rather than choosing a possibly stale dependency by filename.

Every Cargo invocation used:

```sh
CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/spec-http-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo ...
```

The following are verbatim output excerpts from the commands run on the
final source. The test result lines retain their actual timings.

`cargo fmt -p fictionet-protocols` exited zero with no output.

`cargo test -p fictionet-protocols` exited zero:

```text
    Finished `test` profile [optimized + debuginfo] target(s) in 1.72s
test result: ok. 203 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.89s
test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
test result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

The test build emitted the existing unused `PEM_DASHES` warning in
`protocols/src/x509.rs`.

`cargo bench -p fictionet-protocols --lib` exited zero:

```text
    Finished `bench` profile [optimized] target(s) in 11.09s
test result: ok. 0 passed; 0 failed; 203 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

There is no benchmark target in this package. The benchmark harness did not
measure performance; its ignored unit tests are harness behavior.

`cargo clippy -p fictionet-protocols --lib --no-deps -- -D warnings`
exited with status 101. Its final diagnostics concern other modules:

```text
error: constant `PEM_DASHES` is never used
    --> protocols/src/x509.rs:1734:7
error: manual implementation of `.is_multiple_of()`
   --> protocols/src/asn1.rs:603:16
error: large size difference between variants
   --> protocols/src/dns/message.rs:472:1
error: this `if` statement can be collapsed
   --> protocols/src/ndp.rs:906:17
error: this `impl` can be derived
   --> protocols/src/quic.rs:151:5
error: this `if` statement can be collapsed
   --> protocols/src/ssh.rs:605:9
error: expression can be simplified using `Option::unwrap_or()`
  --> protocols/src/ssh/connection.rs:78:45
error: expression can be simplified using `Option::unwrap_or()`
  --> protocols/src/ssh/connection.rs:90:50
error: this `if` statement can be collapsed
   --> protocols/src/tcp.rs:112:13
error: manual `RangeInclusive::contains` implementation
    --> protocols/src/tls.rs:1101:44
error: could not compile `fictionet-protocols` (lib) due to 10 previous errors
```

An earlier clippy run also found a collapsible conditional in the rewritten
HPACK drain loop. That code was fixed; no test was changed.

`cargo doc -p fictionet-protocols --no-deps` exited zero:

```text
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 1.57s
   Generated /home/souvik/Projects/amlalabs/.fictionet-comp-work/spec-http-target/doc/fictionet_protocols/index.html
```

`./verification/aeneas/protocols/translate-http.sh` exited zero and regenerated
the checked-in model without a diff. Aeneas reported:

```text
The crate contains extracted external, unknown definitions: we advise using the option -split-files to allow manually providing these definitions in separate files.
Total execution time: 7.186305 seconds
```

The generated file contains no opaque declaration or axiom declaration.
The new theorem audits below report only standard-library axioms.

`lake build`, in `verification/aeneas/protocols`, exited zero:

```text
info: PrefixInt.lean:960:0: 'PrefixInt.refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
info: PrefixInt.lean:961:0: 'PrefixInt.encoder_refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
info: HttpProofs.lean:906:0: 'HttpProofs.Header.refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
info: HttpProofs.lean:907:0: 'HttpProofs.Header.encoder_refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
info: HttpProofs.lean:908:0: 'HttpProofs.Header.frame_refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
info: HttpProofs.lean:909:0: 'HttpProofs.Hpack.handoff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: HttpProofs.lean:910:0: 'HttpProofs.Hpack.indexed_value' depends on axioms: [propext, Classical.choice, Quot.sound]
info: HttpProofs.lean:911:0: 'HttpProofs.Hpack.update_value' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3636 jobs).
```

Lean also reports the existing module-system advisory for the legacy import
of `Mathlib.Tactic.IntervalCases`. Neither the source nor the generated HTTP
model introduces an axiom. The standard-library axioms used by the new
refinement theorems are propositional extensionality, classical choice and
quotient soundness. No proof uses a native decision axiom.

The following extraction attempts did not fit:

- Full HTTP/2 frames reach `fictionet_codec::layout::List`. Charon rejects
  its upstream `PhantomData<fn() -> T>` field with “Arrow types are not
  supported yet”. The public frame representation contains this concrete
  list type. Replacing that type requires a change outside these files or
  a change to the supplied public interface.
- HTTP/1 and HPACK emitter execution reaches upstream `Each::emit`,
  `room` and `PutArray::emit`. Extraction fails on copying mutable
  borrows and on slice pointer metadata. The HTTP/1 array callback was
  rewritten first; the shared codec failures remained. These dependencies
  were left untouched and the failed roots were not replaced by stubs.

Only the listed source files changed. The shared codec, other protocol
lanes, `lakefile.lean`, crate declarations, dependency manifests and lockfile
are untouched. Temporary commit-message files were created in the workspace
for `git commit -F` and removed.

The independent specifications and their proved theorems are:

| Specification | RFC rules | Theorems in plain words |
| --- | --- | --- |
| `PrefixInt.grammar`, `PrefixInt.digits` | RFC 7541 section 5.1 | Every byte sequence and every finite division into pieces gives the grammar's integer or its truncation/overflow error. Successful parsing preserves the unread suffix. Widths follow the constructor's one-through-eight-bit clamp; the specification states the receiver's sixty-four-bit and continuation-length limits. |
| `PrefixInt.grammar` applied to encoder output | RFC 7541 section 5.1 | Every successful real integer constructor has a complete `PutInteger.next` trace of one through eleven bytes, its reported size equals that length, and the independent grammar reads the original number while preserving any suffix. |
| `HttpProofs.Header.fields`, `Header.grammar` | RFC 9113 section 4.1 | Every input and every finite division into pieces produces exactly the nine-octet header grammar's fields, suffix or truncation error. The reserved stream bit is ignored. |
| `Header.grammar` applied to encoder output | RFC 9113 section 4.1 | Every successful real header encoder's byte array parses to the original fields and leaves any following bytes unread. |
| `Header.minimum`, `Header.frameGrammar` | RFC 9113 sections 4.2 and 6.1 through 6.10 | For every typed header, the real shape checker returns exactly the specified fixed-field count or stream/length error, including SETTINGS acknowledgements and six-octet entries. This theorem checks frame shape before payload parsing. |
| `Hpack.tableOwner` | RFC 7541 sections 2.3.3, 6.1, 6.2 and 6.3 | For every dynamic-table length and negotiated maximum, combined-table indexes and table-size updates satisfy exactly their respective bounds. These are checks by the owner of the dynamic table. |

The HPACK handoff theorem proves that every emitted representation reaches
`Source.next` unchanged, including indexes, sizes, spans, Huffman flags and
indexing modes. The indexed-value and update-value theorems prove that, when
the actual integer machine completes in the corresponding representation
state, its value is handed off unchanged. Those two theorems explicitly
assume the integer transition; they are not whole-block wire refinements.

Additional retained properties establish HTTP field-octet classification
(RFC 9112 section 5), supported HTTP minor versions (section 2.3), HPACK
literal and representation truncation (RFC 7541 sections 5.2 and 6),
Huffman failure and undrained-input rejection (section 5.2), and HTTP/2
setting bounds (RFC 9113 section 6.5.2 and RFC 8441 section 3).
The previous integer and header lemmas remain because they supply
termination, source-parametric reasoning and the encoder/refinement
proofs; none was replaced by an assumed specification.

Not yet covered:

- Independent complete HTTP/1 request, response, field, chunk and trailer
  grammars and their parser refinement theorems.
- Independent complete HPACK literal and block grammars, Huffman code-table
  grammar, and their whole-input, all-cuts refinement theorems.
- Full HTTP/2 frame payload, setting, dependency and preface grammars and
  their parser refinement theorems.
- Ordered, nonoverlapping, exact coverage of HTTP/1 body and HTTP/2 payload
  spans for arbitrary input cuts.
- HTTP/1, HPACK and Huffman encoder refinement.
- The copying performed by `PutInteger.write` and `PutArray.emit` into
  caller-provided output buffers; the proved encoder results concern the
  integer byte-generator trace and the header encoder's stored byte array.
- A performance measurement.
