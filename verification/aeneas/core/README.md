# Core source proofs

Stopped at a Lean compilation failure in the unedited Aeneas extraction.
No theorem was established. Neither the Over composition theorem nor the
allocator theorem is complete. Translation succeeded; verification failed.

## Reproduction

From the repository root:

```sh
bash verification/aeneas/core/extract.sh over
cd verification/aeneas/core
/home/souvik/.elan/bin/lake build
```

The existing extractor runs Charon on the shipping crate, starting from
`crate::over`, with `crate::mem`, `crate::each`, and `crate::driver` opaque.
It does not copy or modify Rust. The generated Lean is retained verbatim in
`over/FictionetCore.lean`. The Lake default target compiles that file; it does
not succeed by building an empty library. The toolchain matches the installed
Aeneas backend. Lake resolves that backend's pinned dependencies.

## Translation output

`bash verification/aeneas/core/extract.sh over` exited successfully. Relevant
output, with progress bars omitted:

```text
   Compiling fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core/core)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 2.24s
[Info ] Imported: /home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core/verification/aeneas/core/over/fictionet_core.llbc
[Info ] Generated: /home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core/verification/aeneas/core/over/FictionetCore.lean
[Warn ] The crate contains extracted external, unknown definitions: we advise using the option -split-files to allow manually providing these definitions in separate files.
[Info ] Total execution time: 1.001977 seconds
```

## Lean failure

`/home/souvik/.elan/bin/lake build`, from this directory, exited with status
one on both attempts. The second attempt's diagnostics begin and end with:

```text
✖ [3591/3593] Building FictionetCore (885ms)
error: over/FictionetCore.lean:399:2: Field `kindHeldInst` has already been declared
error: over/FictionetCore.lean:439:44: Unknown identifier `machine.Machine`
error: over/FictionetCore.lean:442:25: Unknown identifier `machine.Machine`
error: over/FictionetCore.lean:476:2: Unknown identifier `machine.Machine`
error: over/FictionetCore.lean:478:64: Unknown identifier `machine.Machine`
error: over/FictionetCore.lean:499:24: Unknown identifier `machine.Machine`
error: over/FictionetCore.lean:501:39: Unknown identifier `machine.Machine`
error: over/FictionetCore.lean:532:56: Unknown identifier `machine.Machine`
error: over/FictionetCore.lean:535:2: Unknown identifier `machine.Machine`
error: over/FictionetCore.lean:560:24: Unknown identifier `machine.Machine`
error: over/FictionetCore.lean:562:39: Unknown identifier `machine.Machine`
error: over/FictionetCore.lean:608:24: Unknown identifier `machine.Machine`
error: over/FictionetCore.lean:610:39: Unknown identifier `machine.Machine`
```

Further diagnostics report unknown `machine.Machine`, invalid `Mem`
projections, and expected product types throughout the carry, settle, and
step definitions. Lean also reports these error-recovery warnings:

```text
warning: over/FictionetCore.lean:726:2: declaration uses `sorry`
warning: over/FictionetCore.lean:839:2: declaration uses `sorry`
Some required targets logged failures:
- FictionetCore
error: build failed
```

There are no literal unfinished proof terms in the generated text. These
warnings arise during failed elaboration and do not constitute verification.

The generated `machine.Machine` declaration repeats `kindHeldInst` four
times and repeats `coremarkerCopyInst`, `corecmpOrdInst`, and
`corefmtDebugInst` twice each. Generated calls and the Over trait dictionary
also use those ambiguous names. The first duplicate prevents the machine
structure from being declared, invalidating every function that needs it.
The Aeneas command's success therefore does not imply valid Lean output.

## Opaque declarations

The requested search, run from the repository root, produced exactly:

```text
verification/aeneas/core/over/FictionetCore.lean:31:axiom core.option.Option.Insts.CoreFmtDebug.fmt
verification/aeneas/core/over/FictionetCore.lean:60:axiom mem.Mem (B : Type _) : Type
verification/aeneas/core/over/FictionetCore.lean:74:axiom mem.AccountId : Type
verification/aeneas/core/over/FictionetCore.lean:157:axiom mem.Path : Type
```

All four are generated opaque declarations. They represent optional-value
debug formatting, the memory type, account identifiers, and memory paths.
No handwritten assumption or theorem was added. No allocator behavior was
assumed or proved. The text search passes its stated exception but the Lean
build fails, so the completion conditions are not met.

## Rust formatting

The following command exited with status one:

```sh
CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo fmt -p fictionet-core -- --check
```

Rustfmt requested multiline formatting for the existing `let unique =`
expressions in `core/src/mem.rs`, in hunks starting at lines 1320 and 1336.
Check mode preserves the source files owned by the memory job.

## What must change

Aeneas must emit distinct names for the inherited trait dictionaries and
use the corresponding names in projections and implementations. The
translator is outside this job's write scope. No generated Lean was patched,
no replacement machine model was introduced, and no shipping interface was
changed to bypass the failure. Any remaining Lean errors must then be
resolved on a fresh extraction before proving anything.

After core-compose merges changes to `core/src/over.rs` or
`core/src/machine.rs`, rerun the extractor and Lean build. The carry proofs
must establish immediate delivery of each pulled payload exactly once, in
pull order, and forwarding of the receiver's consumption count on lent
sides. The settlement and outer-step proofs must compose those results
under child contracts: correct pull direction, current advertisements,
acceptance of advertised data, unconditional fact acceptance, valid lent
consumption, preservation of ownership, and nonincreasing child work for a
termination argument. Caller initialization and advertisement obligations
must be explicit. Public child mutation must not invalidate cached
advertisements. These are outstanding obligations, not established theorems.

After memory merges `core/src/mem.rs` and its submodules, the Over extraction
still treats that module as opaque. Regenerate it if the allocator interface
changes. The allocator theorem requires a separate transparent extraction
and actual transition proofs for allocation, sharing, splitting, transfer,
freeing, closing, waiter readiness, and reclamation. Its invariant must count
shared spans against every holder and prohibit writable overlap, allowing
shared read-only spans. This run did not attempt that deferred theorem.

No changes are requested in another job's source files to bypass this
translator failure. The composition and allocator theorems remain to be
written after valid Lean extraction is available.
