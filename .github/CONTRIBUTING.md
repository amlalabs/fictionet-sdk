# Contributing

Issues and pull requests are welcome. For a large change, open an issue first.
Report security problems privately as described in [.github/SECURITY.md](.github/SECURITY.md).

## Checks

Use the Rust toolchain pinned in `rust-toolchain.toml` and the Lean toolchain
pinned in `lean-toolchain`.

Before opening a pull request, run `CARGO_TARGET_DIR=<dir> cargo xtask
verify`. Every check of the workspace runs in it, all at once, every time:
fmt, clippy, tests and docs of every crate (clippy and tests also with
every feature on, and each crate with default features also without them),
the translations (`cargo xtask aeneas --check`), the RFC quotes and texts
(`cargo xtask rfc-quotes`), the speed against smoltcp and main (`speed`),
`lake build --wfail` (every proof, acceptance file
and release theorem; the lint plugin every hand-written library loads fails a
raised limit), Batteries' `#lint` with the environment linters of
`tools/lean/envlint` (no `axiom` declaration, nothing resting on the
compiler: `native_decide`, `decide +native`, `bv_decide`) over every
hand-written library, the Lean source checks and the lint's tests, the
counted translations (`cargo xtask counted --check`) and the design checks
(`cargo xtask design`). `cargo xtask verify --help` lists them; `$CARGO_TARGET_DIR/verify/summary.json` records the run. A check that is
not in verify is not a check: add it there, or delete it. The differential
tests against Linux and smoltcp (`cargo xtask difftest`, which needs QEMU and
KVM) are not in verify; run them by hand when a change calls for them.

While working, `lake build <library>`, `lake build +<Module>` and `cargo test
-p <package>` check one part.

### For maintainers

`cargo xtask land` is the one way a commit lands: it rebases the worktree's
commits onto `main`, runs verify on the result, and only when
every check passes moves `main` to it, compare-and-swap (if it
moved meanwhile, it rebases and verifies again). It never pushes. When `XTASK_REMOTE` names a program, verify runs
as `$XTASK_REMOTE <checkout> cargo xtask verify`, on a build machine, in a
checkout of the lander's own at the exact commit that lands. When
`LAND_REQUEST` names a request in a queue directory, it stacks the waiting
requests in queue order, verifies every stacked commit at the same time
(up to `LAND_VERIFIES`), and lands the longest run that passed from the
first (`cargo xtask land --help`).

An RFC acceptance pin that no longer matches names the constants that
changed. `cargo xtask update-pin <theorem|library>... --reason
<ruling:#N|refactor|native>` sets it again when the reason fits the change,
and commits it (see `crates/base/core/verification/README.md`, "The pin").

## Lints

Every crate takes the workspace lints with `[lints] workspace = true` in its
`Cargo.toml`: clippy's `all`, `pedantic` and `nursery` groups, documentation
on every public item, and no unsafe code (`fictionet-c`, the C API, allows
it for the pointers C passes, and each unsafe block there says why it is
sound). `.clippy.toml` limits a function to
70 lines and seven arguments. A function that needs more is split into named
steps, or its arguments become a struct.

The exception is a crate whose refinement proof is in progress (some crates
under `crates/engines/` and `crates/protocols/`). It keeps its own `[lints.rust]` and
`[lints.clippy]` tables, without `pedantic`, `nursery` and the documentation
lints, until its top theorem is proved, because splitting a function changes
its translation and breaks the proofs about it. Cargo cannot take the
workspace lints with some of them off, so the tables repeat the workspace's
Aeneas list. The package fields every crate shares (`version`, `edition`,
`license`, `publish`, `rust-version`) are set once, in `[workspace.package]`.

The workspace lints allow, for every crate, each lint whose fix Aeneas cannot
translate (`?` on an `Option`, say, which becomes an axiom); the list is in
`[workspace.lints.clippy]` in `Cargo.toml`. Never apply these fixes in
translated code, whatever clippy suggests. These were each checked by
translating the fix with the pinned Charon and Aeneas:

| Lint | The fix it asks for | What Aeneas does with it |
|---|---|---|
| `question_mark` | `?` on an `Option` | the `Try` axioms (`?` on a `Result` translates: fix those) |
| `option_if_let_else`, `map_unwrap_or` | `Option::map_or`, `map_or_else` | axioms |
| `manual_unwrap_or`, `manual_unwrap_or_default` | `Option::unwrap_or`, `Option::unwrap_or_default` | axioms |
| `manual_ok_err` | `Result::ok` | an axiom |
| `manual_range_contains` | `RangeInclusive::contains` | an axiom |
| `manual_abs_diff` | `abs_diff` | an axiom |
| `manual_bit_width` | `bit_width` | an axiom |
| `checked_conversions`, `cast_possible_truncation`, `cast_possible_wrap`, `cast_sign_loss` | `TryFrom` between integers | an axiom |
| `tuple_array_conversions` | `<[T; 2]>::from((a, b))` | an axiom |
| `cast_lossless` (only `u64` to `i128`) | `From<u64> for i128` | an axiom: allow it on the function that needs it, with this reason; the other integer `From`s that `crates/base/core` and `crates/base/codec` use translate |
| `equatable_if_let` (only where it asks for `==` on an `Option`) | `==` on an `Option` | an axiom; where it asks for `==` on an enum, write `matches!` |
| `redundant_closure`, `redundant_closure_for_method_calls` | a function path in place of a closure | fails: a function item as `FnOnce` is unimplemented |
| `manual_map` (only where the closure returns a borrow, or maps a borrowed item to its copy or clone) | `Option::map` returning a borrow; then `Option::copied` or `Option::clone` | fails, or axioms; with an owned result it translates: fix those |
| `needless_bitwise_bool` | `&&` and `\|\|` | before an early return, the rest of the function is copied once per operand |
| `mem_replace_option_with_some` | `Option::replace` | an axiom |

These fixes translate, so fix them: `const fn`, `#[must_use]`, `Self`,
`From` between integers (`cast_lossless`; in a `const fn` keep `as`, which
the lint allows there), `let ... else`, `matches!`, `assert_eq!`,
`div_ceil`, `is_multiple_of`, `saturating_sub`, let chains, and taking an
argument by `&` (a shared borrow translates to the value itself).

## Style

A quantity carries its unit in its name: `timeout_ms`, `size_bytes`,
`capacity_segments`. A limit puts its qualifier last: `window_bytes_max`,
`retries_min`. Names then sort with the quantity they limit, and a mix of
units shows at the call.

A two-state field or argument whose meaning isn't obvious from its name
is an enum with named cases, not a bool: `role: Role` with `Client` and
`Server`, not `client: bool`. Where Aeneas refuses such an enum, the bool
stays, with an allow that says why. In translated code, copy the field
into a local before matching on it: a `matches!` on a field read through
a borrow of a struct that holds a borrow stops Aeneas.

Per-packet and per-record work allocates nothing: buffers come from the
constructor. A benchmark of such an operation calls `Bench::steady_state`
(from `tools/bench/support`, `fictionet-bench-support`), which fails it when
a call after the first allocates.
