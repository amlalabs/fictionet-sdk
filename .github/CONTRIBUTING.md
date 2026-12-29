# Contributing

Issues and pull requests are welcome. For a large change, open an issue first.
Report security problems privately, as [SECURITY.md](SECURITY.md) says.

## Setup

- Rust: [rustup](https://rustup.rs). It installs the version in
  `rust-toolchain.toml` by itself.
- Lean, for the proofs: [elan](https://github.com/leanprover/elan). It installs
  the version in `lean-toolchain` by itself. Run `lake exe cache get` once, or
  Lake builds all of Mathlib from its source.
- OCaml, only to translate Rust to Lean: [opam](https://opam.ocaml.org), with the
  packages Aeneas asks for. [docs/proofs.md](../docs/proofs.md#check-it-yourself)
  has the commands.

## While you work

```sh
cargo test -p fictionet-net    # one crate's tests
lake build layerTcp            # one crate's proofs
```

If you change a crate that has a `verification/generated/` folder, translate it
again and mend its proofs in the same pull request:

```sh
export CARGO_TARGET_DIR=$PWD/target
cargo xtask aeneas layer-tcp
```

[docs/writing-proofs.md](../docs/writing-proofs.md) says how the proofs are
written.

## Before a pull request

```sh
CARGO_TARGET_DIR=$PWD/target cargo xtask verify
```

This runs every check: format, clippy, tests, docs, the translation, the quotes
from the RFCs, all proofs, and the speed beside smoltcp and `main`. It needs a
large machine. `cargo xtask verify --help` lists the checks, and
`target/verify/summary.json` has their results. If your machine is too small,
run the tests and `cargo clippy --workspace --all-targets`, and say so in the
pull request.

`cargo xtask difftest` compares the stack with Linux and other stacks. It is not
part of verify; run it when you change what goes on the wire. See
[its README](../tools/difftest/README.md).

Each main theorem has a pin, a hash of what it says. If you change what a
theorem says, or a definition under it, verify fails and names what changed.
[The RFC acceptance test](../crates/base/core/verification/README.md#the-rfc-acceptance-test)
says how to set the pin again.

## Lints

Every crate takes the workspace lints with `[lints] workspace = true` in its
`Cargo.toml`: clippy's `all`, `pedantic` and `nursery` groups, documentation
on every public item, and no unsafe code. Two crates allow it, and each unsafe
block there says why it is sound: `fictionet-c`, the C API, for the pointers C
passes, and `fictionet-block`, in the one module that owns an allocator's memory.
If you change the memory code of either, run its
[Kani proofs](../docs/proofs.md#the-memory-of-a-network). `.clippy.toml` limits a function to
70 lines and seven arguments. A function that needs more is split into named
steps, or its arguments become a struct.

The exception is a crate whose proof is not finished (some crates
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
