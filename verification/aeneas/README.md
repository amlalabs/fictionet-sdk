# Aeneas experiment

This directory connects Charon extraction of shipping Rust to Aeneas and Lean.
It is not a claim that Fictionet is formally verified. A successful extraction
alone is not a correctness proof, and a theorem about the older handwritten
checksum model alone is not a theorem about extracted Rust.

## Proved and open

The checked Lean files import generated definitions of the production
functions. The generated files are unedited Aeneas output.

| Source | Proved against its model | Limits |
| --- | --- | --- |
| `buf/src/store/fixed.rs`, Seq | `push` appends to a `List T`; `pop` removes its last value or returns none when empty; `get`, `len`, and `is_empty` agree with the list. The representation is preserved by push and pop. | Arbitrary element type and capacity, with a valid representation and room for push. Constructor, mutable lookup, insertion, partition point, iteration and fork are open. |
| `buf/src/store/grown.rs`, Seq | Empty construction, push, lookup, length and emptiness agree with a `List T`. Push and lookup agree with the fixed representation when both represent the same list. | Trusts Aeneas's Vec/slice models; push requires space in the machine-size length. Other operations and full representation equivalence remain open. |
| `buf/src/store/fixed.rs`, Fifo | Push appends to a `List T`; pop returns its head and leaves its tail; front returns its head. Empty pop/front and full push behavior are also proved. | Arbitrary capacity. The operation contracts explicitly require room, ring-head/length bounds where used, and that head plus length fits in `usize` for push. Construction and the full API are open. |
| `buf/src/store/fixed.rs`, Table | Only the trivial emptiness observation has a theorem. | Finite-map refinement, insertion, removal, lookup and ordered extraction remain open. This is not a verified Table. |
| `buf/src/arena.rs` | None of the requested properties. | Removed-id invalidation, no slot aliasing, occupied count and lowest reusable slot selection are all open. |
| `src/stdlib/network/ip/checksum.rs`, `fold` | For every `u64`, the translated terminating function returns the existing natural-number fold/complement model, without arithmetic failure. | Rust-to-Lean translation and primitive semantics are trusted. |
| Same module, `update` | For every three `u16` inputs, the translated function returns the RFC 1624 expression in the existing checksum model. Its output composes with the existing arbitrary-list header recomputation theorem. | The composition assumes valid octets, IPv4/TTL conditions, a correct original checksum and agreement between the scalar arguments and header words. It does not translate packet reads or mutations. |
| Same module, `sum` and `checksum` | No source-linked theorem. | Full checksum translation and the accumulation overflow obligation remain open. |

The array Seq model is `SequenceProofs.Represents`; the queue's logical list
model is `ContainerProofs.representsQueue`. The normal Seq representation
uses Aeneas's Vec list. No finite-map correctness proof for Table or Arena
is supplied. The narrow Table observation must not be counted as one.

All printed headline theorem dependencies are `propext`, `Classical.choice`
and `Quot.sound`. There are no handwritten axioms or admitted proofs in
the checked files. Successful Lean checks include the statements' safety
preconditions; they are not proofs that arbitrary malformed container
states satisfy those preconditions.

The existing `Ip.Checksum` and `Ip.Header` modules are imported unchanged.
The bridge reuses their representation/congruence lemmas,
`foldNat_eq_rep`, and `hop_is_recompute`. Their reference-model proofs
carry over to the new Lean toolchain; their handwritten `sum` model has
not thereby become a proof of the Rust accumulation function.

## Source and toolchain

The starting SDK commit is `2daa20572532fd4be211b7ded3daa94c1ee61906`.
Production Rust retains its `1.99.0` toolchain. Extraction uses Charon's own
compiler and therefore also trusts that compiler's interpretation of this
source.

The installations live on the home volume:

| Component | Pin | Location |
| --- | --- | --- |
| Aeneas | `0d21a9ec7bbbb110110cacc14464a47fd71c8705` | `/home/souvik/tools/aeneas` |
| Charon, selected by Aeneas `charon-pin` | `454586e9b770231e66d2062993e632dfc06463e2` | `/home/souvik/tools/aeneas/charon` |
| Charon Rust compiler | `nightly-2026-09-17` | rustup on the home volume |
| Aeneas Lean backend | `leanprover/lean4:v4.36.0-rc2` | elan on the home volume |
| Backend mathlib | `v4.36.0-rc2` | Aeneas backend Lake dependency |

The Aeneas source records its Charon pin, Charon records its Rust toolchain,
and the Aeneas backend records its Lean and mathlib versions. These are
separate from the SDK's Rust toolchain and existing proof packages' toolchains.

Charon reports version `0.1.315`. Its pinned MiniRust submodule is
`c0b555e5b15accc6c1366b1d911a1bfd49c3d9d0`. The first Charon build failed
after 158.311 seconds because that submodule had not been initialized.
The successful release build took 348.813 seconds and peaked at 2.6 GB.
These are installation costs, not proof-check times.

The Aeneas native compiler's successful build took 341.752 seconds and
peaked at 3.5 GB. Its first attempt failed after 4.365 seconds because
Charon's `ppx_deriving_hash` dependency was missing. Lean toolchain and
mathlib cache preparation took 284.223 seconds. OCaml dependencies were
installed with a local opam root at `/home/souvik/tools/opam`.
The Aeneas Lean library build then took 651.091 seconds and peaked at 5 GB.
Installation phases overlapped; summing these times would overstate elapsed
setup time.

## What the source boundary means

The extraction crates import production files by path. They do not contain
copies of the container or checksum algorithms. The checksum functions were
moved from `src/stdlib/network/ip.rs` to `src/stdlib/network/ip/checksum.rs`;
the public names remain reexported from `ip`. The incremental update helper
contains the expression called by the shipping hop operation.

The containers fixture imports `buf/src/store/fixed.rs`. This exposes the
shipping array implementation without enabling unrelated Kani harnesses.
Normal Seq and Arena probes read the shipping `fictionet-buf` crate.
A proof of the array representation would not
by itself prove its equivalence to the normal Vec, VecDeque and BTreeMap
implementations. Existing comparison tests are tests, not an unbounded
refinement proof.

Arena's stale-id property excludes the explicit `renumber` operation, whose
contract forbids continuing to use the renumbered arena. Lowest free slot
means lowest reusable slot: slots retired at the maximum generation are
never reused. Any full Arena proof must state those qualifications.

The checksum accumulator is a `u64`. The existing `sum` contract requires
that accumulation fit. An arbitrary-list theorem over mathematical natural
numbers does not establish the absence of overflow for arbitrary Rust
slices. The source-to-model bridge must discharge that obligation or state
its input bound explicitly.

## Trust boundary

A completed proof through this route trusts rustc's MIR, Charon's extraction,
Aeneas's translation, the stated standard-library models, and Lean's kernel.
Neither translator produces a proof that its translation preserves Rust's
semantics. Allocation failure, physical memory, and machine code are not
covered by a list-based model of a vector. A missing std operation cannot be
silently replaced by an axiom and then counted as proved.

The pinned Charon rejects `--preset=aeneas --monomorphize`: that preset
enables `--no-gen-tuple-structs`, which is incompatible with monomorphization.
It also enables operation and index conversion options that Charon's
validator rejects with monomorphization. A concrete `World<S, P>` experiment
therefore needs a separately tested compatible set of options. No proof of
the world follows from the container or checksum work.

The tool documentation is at [Aeneas](https://github.com/AeneasVerif/aeneas)
and [Charon](https://github.com/AeneasVerif/charon). The pins above, rather
than the current default branches, define this experiment.

## Rerunning

Use the installed tools and the SDK toolchain. All commands below inherit:

```sh
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/step-aeneas-target
export TMPDIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/t
export CARGO_BUILD_JOBS=8
export CARGO_INCREMENTAL=0
```

Each successful target translates its Rust again, builds the Lean dependencies,
then freshly checks the proof file with synchronous Lean elaboration and
per-declaration profiling. The last step is not just a cached Lake result.

```sh
systemd-run --user --scope -p MemoryMax=16G cargo xtask aeneas seq
systemd-run --user --scope -p MemoryMax=16G cargo xtask aeneas grown-seq
systemd-run --user --scope -p MemoryMax=16G cargo xtask aeneas table-fifo
systemd-run --user --scope -p MemoryMax=16G cargo xtask aeneas checksum-arithmetic
```

`translate` and `lean` select individual stages. The full-target probes are:

```sh
systemd-run --user --scope -p MemoryMax=16G cargo xtask aeneas containers translate
systemd-run --user --scope -p MemoryMax=16G cargo xtask aeneas arena translate
systemd-run --user --scope -p MemoryMax=16G cargo xtask aeneas checksum translate
```

Those probes currently fail. Their partial output stays in the target
directory, outside the checked proof sources. A failed stage returns an
error. Full targets cannot be used to report a successful narrow Lean
proof as completion of the full scope.

The task caps its child processes too. It uses Charon's default distributed
sysroot, explicitly selects the Rust package, and enables overflow checks
even though extraction uses Cargo's release profile. `CHARON`, `AENEAS`
and `LAKE` can override the documented executable paths. Logs are in
`$CARGO_TARGET_DIR/aeneas/<target>/`. Aeneas warnings and Lean warnings
are errors for the checked targets.

## Measurements

These are wall seconds from the final task runs on 2026-11-13, with tools
and dependencies already built. Other work ran on the workstation at the
same time. Each process had the requested 16 GB cap. Installation time is
reported separately above.

| Proof file | Charon | Aeneas | Lake preparation | Fresh Lean check | Approximate proof authoring elapsed |
| --- | ---: | ---: | ---: | ---: | --- |
| Array Seq, `containers/Proofs.lean` | 1.362 | 1.579 | 3.051 | 6.992 | 5 minutes |
| Normal Seq and agreement, `containers/GrownSeqProofs.lean` | 1.132 | 1.503 | 3.839 | 6.157 | 2 minutes |
| Fifo and Table observation, `containers/TableFifoProofs.lean` | 0.471 | 1.447 | 8.841 | 5.154 | 11 minutes |
| Checksum arithmetic and composition, `checksum/lean/Proofs.lean` | 0.288 | 1.110 | 4.450 | 6.921 | 8 minutes |

Authoring estimates run from first proof-file drafting to the complete
checked proof, including compilation and debugging. The files share
supporting lemmas; separate active writing time for each theorem was not
tracked. The container lane including extraction experiments and toolchain
waits took about 27 minutes. Installation, investigation and proof writing
overlapped across agents, so their elapsed times should not be added.

The native Lean command profiler gives the following individual declaration
times in seconds. These omit earlier helper declarations and imports, whose
cost is included in the full-file times above. Elaboration was synchronous
so a declaration's time includes checking its proof.

| Proof namespace | Declaration | Seconds |
| --- | --- | ---: |
| `SequenceProofs` | `push_state` | 0.271 |
| | `length_matches` | 0.009 |
| | `take_updated` | 0.022 |
| | `push_matches` | 0.046 |
| | `pop_state` | 0.187 |
| | `pop_matches` | 0.273 |
| | `pop_empty` | 0.017 |
| | `as_ref_eq` | 0.002 |
| | `get_matches` | 0.182 |
| | `empty_matches` | 0.057 |
| `GrownSequenceProofs` | `new_matches` | 0.085 |
| | `push_matches` | 0.146 |
| | `length_matches` | 0.007 |
| | `get_matches` | 0.021 |
| | `empty_matches` | 0.056 |
| | `get_agrees` | 0.031 |
| | `push_agrees` | 0.066 |
| `ContainerProofs` | `ringValues_append` | 0.048 |
| | `ringValues_pop` | 0.068 |
| | `fifo_full_rejects_push` | 0.013 |
| | `fifo_push` | 0.251 |
| | `fifo_push_appends` | 0.024 |
| | `fifo_pop` | 0.283 |
| | `fifo_pop_removes_first` | 0.035 |
| | `fifo_push_refines_list` | 0.011 |
| | `fifo_pop_refines_list` | 0.024 |
| | `fifo_pop_empty` | 0.008 |
| | `fifo_front_refines_list` | 0.191 |
| | `fifo_front_empty` | 0.006 |
| | `table_empty_iff` | 0.017 |
| `ChecksumProofs` | `rep_step` | 0.171 |
| | `fold_loop_spec` | 0.867 |
| | `fold_spec` | 0.042 |
| | `update_spec` | 0.148 |
| | `update_is_recompute` | 0.051 |

The first broad Charon runs took 18.104 seconds for normal containers plus
Arena and 6.462 seconds for the array fixture plus Arena. Both frontend
translations succeeded. Aeneas acceptance was a separate step and did not
succeed for the full APIs. The old `Ip.Checksum` file checked unchanged on
the new Lean toolchain in 34.745 seconds before the bridge was written.

## Translation blockers

| Final broad probe | Charon seconds | Aeneas seconds before failure | First reported blocker |
| --- | ---: | ---: | --- |
| Full fixed containers | 0.550 | 0.532 | Unsupported iterator function signature. |
| Shipping Arena | 1.273 | 0.597 | Function type in `Id`'s `PhantomData<fn() -> T>`. |
| Full checksum | 0.441 | 1.677 | Inconsistent `PtrMetadata` projection for the odd-byte slice pattern. |

Isolated probes also found unsupported inline array constants in all three
array constructors; `--inline-anon-consts` did not repair them. Mutable
Seq lookup failed in `Option::as_mut` even with promoted MIR. Table lookup's
closure failed with a non-endable borrow abstraction. The checksum's
`as_chunks` calls also lack builtin models. No placeholder external axioms
from these failed translations are included in the checked proof targets.

The normal containers were tried first. Vec has a usable Aeneas model for
the proved Seq operations. VecDeque and BTreeMap have no supplied models
at this pin, so the queue proof uses the array implementation. No general
equivalence proof connects that queue to VecDeque. Arena was tried with
both container representations; its Id type blocks either choice. The
Id marker was not changed because a different marker can change Rust's
variance and automatic thread-safety traits.

No `World<S, P>` was translated or proved. The standard Aeneas preset's
monomorphization incompatibility was confirmed at the command line, and
the foundational Arena proof remains blocked. No result here establishes
the world's state, scheduler, budget or allocation properties.

## Production checks and assessment

The shipping changes are a checksum module move with an inline update
helper, and the zero-capacity array Table correction. The latter, which
the Verus work found too and whose form is kept, returns `None` from an
empty table before it reaches slot zero, and has a focused empty table
regression test. The checksum algorithm and its accumulation
precondition are unchanged.

The affected buffer store tests and the shipping checksum/hop regressions
passed. The xtask tests passed. Strict clippy checks ran on all targets of
the changed workspace crates; documentation builds and formatting checks
also passed. The extraction fixtures passed clippy. The first SDK test
build took 17 minutes 10 seconds; the checksum test itself took 0.01 seconds.
That compilation cost is not included in the proof times. No full workspace
test suite was run, following the shared instructions for this lane.

I would not select Aeneas as the faster complete route for the requested
scope yet. It produced useful source-linked proofs with 5–7 second fresh
file checks and a roughly eight-minute checksum bridge authoring window,
but installation occupied about 17 minutes and the central Arena claims
still cannot reach Lean. The existing Lean library is a real advantage for
checksum arithmetic; it did not remove the source-translation blockers.

There are no equivalent Verus measurements in this lane, so a numeric
speedup or an overall winner would be invented. Compare the other lane's
actual coverage and authoring time, especially its Arena result, before
choosing. The measurements here support retaining these narrow Aeneas
proofs; they do not support claiming Fictionet or the complete container
API formally verified.
