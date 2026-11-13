# Verus trial

The answer for these two shipping targets in this trial is **no**: neither
requested theorem was proved. Verus reaches the production source, but the
SDK has no Verus contracts for the containers and surrounding operations on
which the targets depend. This is not evidence that the algorithms cannot
be verified with Verus. It is evidence that the proposed source inclusion
alone is insufficient. Fictionet cannot be called formally verified on the
basis of this trial.

## Measured results

The final runs used the xtask runner on this worktree. Both returned failure
before SMT verification. Wall times include Cargo work and contention with
other workstation builds; the internal times are Verus's own `--time` output.

| Target | Runner wall time | Verus internal time | Result |
| --- | ---: | ---: | --- |
| World step guarantee | 38.667 s | 20.140 s | Translation stopped at external container types and unregistered supporting SDK types. No theorem. |
| Budget ledger | 15.159 s | 14.177 s | Translation stopped at Arena/Seq methods and `Option::is_some_and` without contracts. No theorem. |

Both Cargo Verus invocations exited with status 101; the combined xtask
command exited with status 1. SMT time was zero for both. There is no
successful proof time to report. The detailed reports are [world.md](world.md)
and [budget.md](budget.md).

Setup errors were corrected before these runs: importing the bundled
`vstd.vir`, using compatible target-selection flags, specification imports
and ordering, and the attribute form for constants. A raw constant
annotation initially triggered an internal Verus error; the supported macro
form fixed that error. Lifetime checking was not disabled. These setup
errors are not counted as evidence that the target algorithms are
unsupported. The pinned release rejects `--no-cheating` together with
module selection; the runner therefore omits that option and the trust
boundary is enumerated below.

## Toolchain

The trial uses [Verus release 0.2026.11.02.8bf68ee](https://github.com/verus-lang/verus/releases/tag/release/0.2026.11.02.8bf68ee),
commit `8bf68ee741df833ea5d0fe6a2255126fdea87e47`, installed at
`/home/souvik/tools/verus/0.2026.11.02.8bf68ee/verus-x86-linux`.
The Linux x86 archive's SHA-256 is
`f3a0119292df8855e4435da8130bee1873b0e6a60c306accf81a08ea687bba3c`,
matching the release asset's published digest.

Verus requires `1.99.1-x86_64-unknown-linux-gnu`, installed with the minimal
profile and `rustc-dev`. Its rustc is `1.99.1 (58cf8f9c3 2026-10-13)`.
The SDK's `rust-toolchain.toml` still selects `1.99.0`. The installed release
contains its own `vstd` and solver. Neither the tool nor its download lives
under `/tmp` or `~/.cache`.

## Running the trial

From the repository root:

```sh
systemd-run --user --scope -p MemoryMax=16G env CARGO_BUILD_JOBS=8 CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/step-verus-target TMPDIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/step-verus-target/tmp cargo xtask verus
```

Append `world` or `budget` to select one target. Set `VERUS_PATH` to the
`verus` executable to use another installation of the same pinned release.
The command checks the version, caps each verifier process at 16 GiB,
uses eight Cargo jobs, prints elapsed wall time, and returns failure when
verification fails. Temporary files and build artifacts stay under the one
target directory. Cargo Verus requires its `focus` mode for module selection;
that mode puts its artifacts in a subdirectory of this target and does not
verify dependency crates.

## Connection to production

The runner asks Cargo Verus to read the shipping `fictionet` library through
its normal `src/lib.rs` entry. There is no copied world or ledger algorithm,
and no replacement container implementation. The normal dependency graph is
compiled with Verus's Rust toolchain. The bundled `vstd` library and its
`vstd.vir` proof metadata are supplied only to the verifier. Conditional
annotations and specifications beside the source
are erased from ordinary SDK builds.

The world selection includes its child modules, including `Core` wake
handling and `Env::wake_at`. The budget selection selects `world::budget`.
Neither selection makes the dependency implementations formally verified.

The `verus_world` and `verus_budget` configuration flags select only which
annotations and specifications are active. They do not select different
runtime implementations. Verus translates annotated items before its module
filter chooses proof obligations, so this separation prevents an annotation
error in one target from obscuring the other target's result.
Use the xtask command above: a bare `cargo verus` invocation without these
flags does not activate the trial annotations and is not a check of either
requested theorem.

## Meaning of the requested claims

The world postcondition is attached to `World::step`: if it returns `Ok`,
the ready queue is empty and the deadline is absent or strictly after `now`.
The wake specification requires refusal at or before `now` without changing
the declared wake, and retaining the earliest accepted wake. This is partial
correctness, not a termination claim. Procs that keep readying one another
can make `step` run forever, as its existing implementation documents.

The [budget specifications](budget.md) state exact ancestor updates, subtree
refunds and the invariant relating each node's count to owned holdings. The
ancestry recursion uses the number of live nodes, not a fixed proof bound.
An unbounded induction must cover initialization and preservation for every
valid operation; writing the invariant alone does not establish that
induction. Ownership, generation identity, live parents and machine-integer
capacity remain necessary conditions. In particular, copying a charge with
`Fork` inside one world does not make a second paid holding.

## Trust and remaining obligations

No target algorithm has an `external_body`, and no `assume` or
`assume_specification` is added. The budget trial declares the actual
external `Id`, `Arena` and `Seq` types as opaque using
`external_type_specification` and `external_body` on datatype declarations.
Those declarations expose no representation or method semantics; they do
not establish the containers' behavior. Their recursive type declarations
also need review when constructing a complete trusted interface.

The world time predicates use Verus's `PartialOrdSpec` interface for the
actual `Instant` type. They do not prove correspondence between that
interface and the shipping derived comparison. No clock-ordering axiom is
introduced. `deadline` has a generated specification from its production
body, with a correspondence obligation; that obligation has not passed.

Any eventual proof relies on Verus, its bundled `vstd` specifications and
solver, Rust's compilation/ownership semantics, and the ordinary execution
environment. This trial establishes neither target theorem even relative
to that base. In particular, normal Rust compilation of dependencies is
not a proof of their contracts.

World verification still needs a well-formed core invariant, queue/slot
correspondence, wake ordering and removal, and framing for every permitted
`Env` operation. An arbitrary `P::step` or cancellation callback must
preserve the clock and wake invariant. Assuming the desired outcome of
`step_one`, `fire`, `install` or `wake_at` would assume essential parts of
the claim. The existing runtime assertions in `step` remain proof
obligations. The incrementing `u64` arming counter also needs a capacity
condition for a stronger panic-freedom theorem.

## Cost of the rest of the list

There is no successful target proof from which to measure proof throughput
or predict solver time. The measured result is that tool installation,
direct source integration and specification drafting did not suffice to
complete either theorem in this trial. Extending a solver timeout will not
supply the missing contracts.

These are planning ranges for an experienced Verus engineer, not measured
delivery promises. They assume a reusable, explicitly trusted container
interface. Proving that interface itself adds work.

| Remaining scope | Planning range | Reason |
| --- | --- | --- |
| Ledger invariant and its thirteen methods | Several days to a few weeks | Eleven container operations, six walks/scans, owned holdings, and initialization/preservation. |
| World step guarantee | Several days to a few weeks after the container interface | Queue/slot and wake invariants, time comparisons, callback framing, retirement and cancellation. |
| Ledger holders | Several days per simple holder; weeks across the list | Each must preserve its exact holdings relation on success, failure, cancellation and retirement. A ledger proof alone does not cover these. |
| TCP sequence comparisons | One to three days | Small wrapping arithmetic; the specification must handle the ambiguous half-range explicitly. |
| Internet checksum and incremental update | Two to five days | Arithmetic and slice loop invariants; input-size and accumulator-overflow conditions must match the shipping implementation. |
| HPACK integer and string round trips | One to three weeks | Prefix arithmetic plus fragmented input, byte-sequence operations, string/Huffman coding and errors. |
| HTTP request framing against the RFC grammar | Several weeks | A separately stated grammar and refinement across header parsing, conflicting fields, chunking and incremental input. |

The short arithmetic targets are better candidates for the next measured
proof than promising the whole list from this result. None of these ranges
supports a claim that all of Fictionet is formally verified.

## Production changes and validation

The runtime bodies and representations are unchanged. The retained changes
are conditional specification functions and verification annotations in
`src/world/` and `src/time.rs`, a conditional macro-hygiene feature in
`src/lib.rs`, and Cargo's verification opt-in and declared configuration
names. Normal builds have no new dependency. The runner is implemented in
`xtask`; there are no shell scripts, generated checks or output-pinning tests.

Validation uses the SDK's pinned Rust `1.99.0`, the same home-volume target,
eight Cargo jobs and a 16 GiB scope for each Cargo command:

- `cargo test -p fictionet --lib world::` passes the existing world tests,
  including wake refusal, step postconditions, ancestor budgets, retirement,
  cancellation and forks.
- `cargo test -p xtask --all-targets` passes.
- `cargo clippy -p fictionet --all-targets -- -D warnings` passes.
- `cargo clippy -p xtask --all-targets -- -D warnings` passes.
- `cargo doc -p fictionet -p xtask --no-deps` passes, with one pre-existing
  redundant-link warning in `src/stdlib/network/packet.rs`.
- Rustfmt checks on all changed Rust files and `git diff --check` pass.

No test was weakened, skipped or given an added wait. There is no benchmark
claim because no executable algorithm changed. These normal checks establish
build compatibility and exercised behavior, not the missing Verus theorems.
