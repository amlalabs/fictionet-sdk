**Files deleted**

The deletion-only commit from the preceding run remains before the rewrite. It deleted the following original files before their replacements were written.

| File | Lines |
| --- | ---: |
| `codec/src/ber.rs` | 258 |
| `codec/src/held.rs` | 184 |
| `codec/src/layout.rs` | 1894 |
| `codec/src/leb128.rs` | 155 |
| `codec/src/lib.rs` | 48 |
| `codec/src/parse.rs` | 827 |
| `codec/src/view.rs` | 361 |
| `codec/tests/blocks.rs` | 881 |
| `codec/tests/drive/mod.rs` | 327 |
| `codec/tests/layouts.rs` | 987 |
| `codec/tests/views.rs` | 251 |

Only `codec/src/held.rs` remains absent. Merging main also imported its deletion of `core/src/kind.rs` (12 lines). This continuation deletes no additional source file.

**Files written**

These are the final codec-job files, including the preceding rewrite. The generated Lean files are unedited Aeneas output. The Rust fixture reuses the existing `Split` layout from `codec/tests/layouts.rs`.

| File | Lines |
| --- | ---: |
| `codec/src/ber.rs` | 249 |
| `codec/src/layout.rs` | 1830 |
| `codec/src/leb128.rs` | 151 |
| `codec/src/lib.rs` | 18 |
| `codec/src/parse.rs` | 604 |
| `codec/src/view.rs` | 286 |
| `codec/tests/blocks.rs` | 377 |
| `codec/tests/drive/mod.rs` | 293 |
| `codec/tests/layouts.rs` | 500 |
| `codec/tests/views.rs` | 156 |
| `core/src/lib.rs` | 38 |
| `core/src/piece.rs` | 181 |
| `verification/aeneas/codec/FictionetCodec.lean` | 2205 |
| `verification/aeneas/codec/CodecLayouts.lean` | 755 |
| `verification/aeneas/codec/Proofs.lean` | 30 |
| `verification/aeneas/codec/LayoutProofs.lean` | 24 |
| `verification/aeneas/codec/layout.rs` | 11 |
| `verification/aeneas/codec/translate.sh` | 68 |
| `verification/aeneas/codec/lakefile.lean` | 15 |
| `verification/aeneas/codec/lean-toolchain` | 1 |
| `verification/aeneas/codec/README.md` | 470 |

This continuation removes the unused whole-slice endian methods, names generated parser scopes after their layouts, and renames view arguments to avoid Lean namespace collisions. The remaining Rust changes after the merges are formatting. The merges preserve main's removal of Arm, Alt, Label and Bytes and its Stream::fork interface. Protocol changes come only from merging main; this branch has no protocol diff against main.

The diff was compared with Fable's parser-bytes design. Parsing pulls u8 values, retains numbers and message positions, and stops with one pending result. The engine owns the buffers. Piece and take as they read are:

```rust
//! Owned ranges of the buffers held by a machine.

use crate::Source;

/// An owned buffer and a range of it.
#[derive(Clone, Debug)]
pub struct Piece<B> {
    bytes: B,
    start: usize,
    end: usize,
}

impl<B: AsRef<[u8]>> Piece<B> {
    /// All of `bytes`.
    pub fn new(bytes: B) -> Self {
        let end = bytes.as_ref().len();
        Self {
            bytes,
            start: 0,
            end,
        }
    }

    /// The count of bytes left in the range.
    pub fn len(&self) -> usize {
        self.end.saturating_sub(self.start)
    }

    /// Whether the range is empty.
    pub fn is_empty(&self) -> bool {
        self.start >= self.end
    }

    /// Where the range starts in the buffer.
    pub fn start(&self) -> usize {
        self.start
    }

    /// The whole buffer, for reading positions counted in it.
    pub fn buffer(&self) -> &B {
        &self.bytes
    }

    /// Keeps at most the first `len` bytes of the range.
    pub fn truncate(&mut self, len: usize) {
        if len < self.len() {
            self.end = self.start.saturating_add(len);
        }
    }
}

impl<B: AsRef<[u8]>> AsRef<[u8]> for Piece<B> {
    fn as_ref(&self) -> &[u8] {
        match self.bytes.as_ref().get(self.start..self.end) {
            Some(bytes) => bytes,
            None => &[],
        }
    }
}

impl<B: AsRef<[u8]>> Source<u8> for Piece<B> {
    fn next(&mut self) -> Option<u8> {
        if self.is_empty() {
            return None;
        }
        let byte = *self.bytes.as_ref().get(self.start)?;
        self.start = self.start.checked_add(1)?;
        Some(byte)
    }
}

/// Takes the first `n` bytes. The whole piece moves; a partial piece
/// gets a second owner of the buffer.
pub fn take<B: AsRef<[u8]> + Clone>(held: &mut Option<Piece<B>>, n: usize) -> Option<Piece<B>> {
    let mut piece = held.take()?;
    if n >= piece.len() {
        return Some(piece);
    }
    let end = piece.start.saturating_add(n);
    let front = Piece {
        bytes: piece.bytes.clone(),
        start: piece.start,
        end,
    };
    piece.start = end;
    *held = Some(piece);
    Some(front)
}
```

Parse as it reads is:

```rust
/// A byte machine whose outputs hold values and positions, never input buffers.
pub trait Parse: SM<u8> + Source<Result<Fed<Self::Out>, Self::Error>> {
    type Out;
    type Error;
    fn end(&mut self) -> Result<(), Self::Error>;
    fn reset(&mut self);
    /// Shows a value using bytes supplied by their owner.
    fn show<V: View>(&self, found: &Self::Out, place: Place<'_>, output: &mut V);
}
```

`Fed` has only `More(T)` and `Last(T)`. `layout!` writes numeric fields, fixed arrays and message-relative spans, a `byte` transition, a `step` loop pulling bytes, and one output slot. Parser scopes use their layout names so Lean references are valid. Emit retains its interface.

The translation includes the actual Parse trait, Uint, Seq, LEB128, both BER parsers, and the macro-generated Split parser's byte, step and next functions. The five Lean laws establish that outputs are taken once, completed parsers leave their sources untouched, and resetting LEB128 preserves its limits.

**Command output**

Every cargo invocation below used:

```bash
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo ...
```

`cargo fmt -p fictionet-core -p fictionet-codec` exited zero and produced no output.

`cargo test -p fictionet-core -p fictionet-codec` exited zero:

```text
   Compiling fictionet-codec v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces/codec)
    Finished `test` profile [optimized + debuginfo] target(s) in 0.65s
     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target/debug/deps/fictionet_codec-307266690e0fdfc8)

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

     Running tests/blocks.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target/debug/deps/blocks-46efee2a27247cde)

running 13 tests
test arrays_round_trip_and_empty_arrays_leave_input_alone ... ok
test lines_are_positions_in_the_message_at_every_cut ... ok
test base128_round_trips_and_refuses_nonminimal_or_large_numbers ... ok
test ascii_helpers_follow_their_definitions ... ok
test ber_lengths_respect_canonical_form_limits_and_input_end ... ok
test numeric_limits_and_partial_numbers_report_errors ... ok
test prefixed_bytes_report_the_same_message_span_at_every_cut ... ok
test repeated_values_end_once_without_taking_the_next_message ... ok
test fixed_numbers_follow_byte_order_and_ignore_chunk_boundaries ... ok
test sequential_parsers_and_emitters_keep_their_order ... ok
test variable_numbers_round_trip_across_all_cuts ... ok
test base64_round_trips_and_validation_checks_padding_and_unused_bits ... ok
test checksums_follow_their_definitions_and_are_independent_of_chunks ... ok

test result: ok. 13 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.03s

     Running tests/layouts.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target/debug/deps/layouts-98d252ec66cb568a)

running 11 tests
test all_strict_prefixes_of_a_fixed_message_are_incomplete ... ok
test invalid_spans_and_lengths_are_not_emitted ... ok
test bits_round_trip_with_both_byte_orders_and_enforce_rules ... ok
test covering_lengths_cannot_end_early_or_leave_spare_bytes ... ok
test field_rules_refuse_before_the_following_field_is_consumed ... ok
test list_and_choice_views_cover_the_wire ... ok
test layout_views_cover_the_supplied_bytes_and_keep_their_values ... ok
test tagged_choices_read_the_selected_arm_at_every_cut ... ok
test unbounded_choice_bytes_end_at_the_covering_length ... ok
test covered_lists_read_and_write_their_counts_and_positions ... ok
test nested_records_keep_message_spans_across_every_pair_of_cuts ... ok

test result: ok. 11 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.02s

     Running tests/views.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target/debug/deps/views-046fd74159527c77)

running 5 tests
test end_outputs_survive_until_the_owner_takes_them ... ok
test numeric_views_show_the_values_given_to_the_emitters ... ok
test moved_views_preserve_values_and_printed_views_preserve_tree_shape ... ok
test split_lines_are_shown_from_the_owners_bytes ... ok
test sequential_and_repeated_values_show_contiguous_fields ... ok

test result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target/debug/deps/fictionet_core-d9f077f29bf63459)

running 4 tests
test entropy::tests::a_fork_takes_32_bytes_and_the_same_forks_give_the_same_streams ... ok
test entropy::tests::fork_and_rand_reads_keep_partial_bytes ... ok
test piece::tests::pulling_and_truncating_a_nonclone_buffer_preserves_its_identity ... ok
test piece::tests::splits_partition_the_unread_range_and_clone_only_the_front_part ... ok

test result: ok. 4 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

     Running tests/timers.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target/debug/deps/timers-29cd773a93608117)

running 1 test
test seeded_operations_agree_and_obey_pending_deadlines ... ok

test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.13s

     Running tests/use_ratelimit.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target/debug/deps/use_ratelimit-5824989c8accd969)

running 3 tests
test burst_is_bounded_and_blocked_traffic_stays_at_the_host ... ok
test fractional_refills_preserve_order_and_obey_the_token_envelope ... ok
test idle_credit_is_capped_and_invalid_inputs_report_errors ... ok

test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

     Running tests/world.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target/debug/deps/world-560b0f945c7deab0)

running 2 tests
test an_unread_peer_leaves_writes_at_the_writer ... ok
test both_directions_deliver_each_write_in_order ... ok

test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

   Doc-tests fictionet_codec

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

   Doc-tests fictionet_core

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

`cargo clippy -p fictionet-core -p fictionet-codec --all-targets` exited zero:

```text
    Checking fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces/core)
warning: manual implementation of `Option::map`
   --> core/src/timers.rs:162:9
    |
162 | /         match self.entries[position].take() {
163 | |             Some((_, key)) => Some(key),
164 | |             None => None,
165 | |         }
    | |_________^ help: try: `self.entries[position].take().map(|(_, key)| key)`
    |
    = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.99.0/index.html#manual_map
    = note: `#[warn(clippy::manual_map)]` on by default

warning: manual implementation of `Option::map`
   --> core/src/timers.rs:172:9
    |
172 | /         match &self.entries[self.len - 1] {
173 | |             Some((deadline, _)) => Some(*deadline),
174 | |             None => None,
175 | |         }
    | |_________^ help: try: `self.entries[self.len - 1].as_ref().map(|(deadline, _)| *deadline)`
    |
    = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.99.0/index.html#manual_map

warning: `fictionet-core` (lib) generated 2 warnings (run `cargo clippy --fix --lib -p fictionet-core -- ` to apply 2 suggestions)
    Checking fictionet-codec v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces/codec)
warning: this assertion is always `false`
   --> core/src/piece.rs:161:21
    |
161 |                     assert!(false, "a held piece is returned");
    |                     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    |
    = help: replace this with `panic!()` or `unreachable!()`
    = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.99.0/index.html#assertions_on_constants
    = note: `#[warn(clippy::assertions_on_constants)]` on by default

warning: `fictionet-core` (lib test) generated 3 warnings (2 duplicates)
warning: this `if` statement can be collapsed
   --> codec/src/parse.rs:431:13
    |
431 | /             if self.ended {
432 | |                 if let Err(error) = self.second.end() {
433 | |                     self.given = true;
434 | |                     return Some(Err(SeqError::Second(error)));
435 | |                 }
436 | |             }
    | |_____________^
    |
    = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.99.0/index.html#collapsible_if
    = note: `#[warn(clippy::collapsible_if)]` on by default
help: collapse nested if block
    |
431 ~             if self.ended
432 ~                 && let Err(error) = self.second.end() {
433 |                     self.given = true;
434 |                     return Some(Err(SeqError::Second(error)));
435 ~                 }
    |

warning: `fictionet-codec` (lib test) generated 1 warning (1 duplicate)
warning: `fictionet-codec` (lib) generated 1 warning (run `cargo clippy --fix --lib -p fictionet-codec -- ` to apply 1 suggestion)
warning: this assertion is always `false`
   --> codec/tests/blocks.rs:121:9
    |
121 |         assert!(false, "the source line contains no delimiter");
    |         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    |
    = help: replace this with `panic!()` or `unreachable!()`
    = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.99.0/index.html#assertions_on_constants
    = note: `#[warn(clippy::assertions_on_constants)]` on by default

warning: `fictionet-codec` (test "blocks") generated 1 warning
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.38s
```

`cargo doc -p fictionet-core -p fictionet-codec --no-deps` exited zero:

```text
    Checking fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces/core)
 Documenting fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces/core)
 Documenting fictionet-codec v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces/codec)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.26s
   Generated /home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target/doc/fictionet_codec/index.html and 1 other file
```

`cargo bench -p fictionet-core -p fictionet-codec` exited zero:

```text
   Compiling fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces/core)
   Compiling fictionet-codec v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces/codec)
    Finished `bench` profile [optimized] target(s) in 0.19s
     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target/release/deps/fictionet_codec-8bdeb516db5dce54)

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target/release/deps/fictionet_core-ca498e1f3795cd03)

running 4 tests
test entropy::tests::a_fork_takes_32_bytes_and_the_same_forks_give_the_same_streams ... ignored
test entropy::tests::fork_and_rand_reads_keep_partial_bytes ... ignored
test piece::tests::pulling_and_truncating_a_nonclone_buffer_preserves_its_identity ... ignored
test piece::tests::splits_partition_the_unread_range_and_clone_only_the_front_part ... ignored

test result: ok. 0 passed; 0 failed; 4 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

`bash verification/aeneas/codec/translate.sh` exited zero:

```text
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.02s
[Info ] Imported: verification/aeneas/codec/.lake/fictionet_codec.llbc
[Info ] Generated: verification/aeneas/codec/FictionetCodec.lean
[Warn ] The crate contains extracted external, unknown definitions: we advise using the option -split-files to allow manually providing these definitions in separate files.
[Info ] Total execution time: 0.763976 seconds
[Info ] Imported: verification/aeneas/codec/.lake/codec_layouts.llbc
[Info ] Generated: verification/aeneas/codec/CodecLayouts.lean
[Warn ] The crate contains extracted external, unknown definitions: we advise using the option -split-files to allow manually providing these definitions in separate files.
[Info ] Total execution time: 0.470382 seconds
ℹ [3593/3600] Replayed Proofs
info: Proofs.lean:25:0: 'CodecProofs.leb128_reset_preserves_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Proofs.lean:26:0: 'CodecProofs.leb128_output_is_taken_once' depends on axioms: [propext, Quot.sound]
info: Proofs.lean:27:0: 'CodecProofs.leb128_stops_when_given' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fictionet_codec.core.num.U32.saturating_mul,
 fictionet_codec.core.num.U64.checked_shl]
info: Proofs.lean:28:0: 'fictionet_codec.leb128.Leb128.Insts.Fictionet_coreSMU8.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fictionet_codec.core.num.U32.saturating_mul,
 fictionet_codec.core.num.U64.checked_shl]
ℹ [3598/3600] Replayed LayoutProofs
info: LayoutProofs.lean:20:0: 'LayoutProofs.output_is_taken_once' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LayoutProofs.lean:21:0: 'LayoutProofs.stops_when_given' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 codec_layouts.U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
 codec_layouts.core.num.U32.saturating_mul,
 codec_layouts.core.num.U64.checked_shl,
 codec_layouts.core.num.U64.checked_shr,
 codec_layouts.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 codec_layouts.core.option.Option.Insts.CoreOpsTry_traitTry.branch]
info: LayoutProofs.lean:22:0: 'codec_layouts.Split.Parser.byte' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 codec_layouts.U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
 codec_layouts.core.num.U32.saturating_mul,
 codec_layouts.core.num.U64.checked_shl,
 codec_layouts.core.num.U64.checked_shr,
 codec_layouts.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 codec_layouts.core.option.Option.Insts.CoreOpsTry_traitTry.branch]
Build completed successfully (3600 jobs).
```

The translation script runs `lake build` in `verification/aeneas/codec`. Both models and both proof libraries are default build targets. It obtains metadata paths from the actual cargo artifact output and builds dependencies with Charon's MIR settings. No stored artifact hashes select the input.

**Anything that did not fit**

- PutLeb128::emit and PutBase128::emit trigger Aeneas loop-borrow join errors; emitter implementations are excluded.
- Until::show triggers an Aeneas borrow-reduction error; its Parse implementation is excluded.
- Array's generated name shadows Lean's Array model; its parser implementations are excluded.
- Repeat::end produces a generated constructor name shadowed by its type parameter; its Parse implementation is excluded.
- Layout's emitter GAT is unsupported; its trait, constructor and associated implementations are excluded from the layout graph, which checks Split's byte, step and next functions.
- Debug formatting is excluded from the parser translation target.
- The two generated models introduce colliding global instance names when imported together; each proof library imports its own unedited model.
- A wider Header extraction was stopped after symbolic expansion exceeded eight gigabytes; the checked macro fixture is the existing Split bit layout.
- Initial proof builds used the wrong result namespace; this was corrected to Std.Result without changing the statements.

Clippy exits successfully with existing manual-map, constant-assertion and collapsible-if warnings. The timers warnings are outside this job. Cargo bench has no benchmark cases here: it reports zero measurements and skips ordinary unit tests in benchmark mode. No test was loosened, skipped or given a wait.

There are no proof holes or project axioms. The logical standard-library axioms reported by Lean are `propext`, `Classical.choice` and `Quot.sound`. The complete additional generated standard-library declarations across the two models are:

```text
U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from
core.num.U32.saturating_mul
core.num.U64.checked_shl
core.num.U64.checked_shr
core.option.Option.and_then
core.option.Option.filter
core.option.Option.Insts.CoreOpsTry_traitTry.branch
core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
```

The per-declaration axiom output above gives the transitive dependencies of the five laws and the translated LEB128 step and layout byte functions. These are the verification boundaries; no behavior is supplied by a project axiom.

**Anything left**

Both required done commands pass. General layout construction, emission and parser cases outside the selected translation roots remain outside these proofs. Protocol migration belongs to the protocol lanes. Nothing else remains in this job.
