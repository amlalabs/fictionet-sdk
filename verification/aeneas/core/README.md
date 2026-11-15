# Core source proofs

Neither requested theorem is proved. The shipping Over extraction builds
in Lean. The shipping allocator translates, but its unmodified extraction
does not elaborate in Lean. Successful translation or compilation of Over
does not establish its composition theorem.

The old report and Over extraction were deleted in a separate commit before
these files were written. Both extractions were regenerated from the shipping
crate without copying or changing Rust. The extractor, Lake configuration,
and toolchain file are unchanged. No handwritten Lean declaration was added.
The allocator extraction is retained verbatim so its failures can be inspected.

Reproduce from the repository root, running the Lean commands sequentially:

```sh
bash verification/aeneas/core/extract.sh over
bash verification/aeneas/core/extract.sh mem
cd verification/aeneas/core
/home/souvik/.elan/bin/lake build
/home/souvik/.elan/bin/lake env lean mem/FictionetCore.lean
```

The Lake default target checks only `over/FictionetCore.lean`. The separate
Lean command checks `mem/FictionetCore.lean`; the successful default build
must not be presented as an allocator build. Neither file contains a
composition or allocator invariant theorem.

Both extraction commands exited zero. Final output from the generators,
with terminal progress displays omitted:

```text
[Info ] Generated: /home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core/verification/aeneas/core/over/FictionetCore.lean
[Warn ] The crate contains extracted external, unknown definitions: we advise using the option -split-files to allow manually providing these definitions in separate files.
[Info ] Total execution time: 0.611980 seconds
```

```text
[Info ] Generated: /home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core/verification/aeneas/core/mem/FictionetCore.lean
[Warn ] The crate contains extracted external, unknown definitions: we advise using the option -split-files to allow manually providing these definitions in separate files.
[Info ] Total execution time: 4.769373 seconds
```

The first Lake build fetched its pinned dependencies and finished with:

```text
✔ [3591/3593] Built FictionetCore (2.3s)
Build completed successfully (3593 jobs).
```

The final `/home/souvik/.elan/bin/lake build`, from this directory, exited
zero and printed:

```text
Build completed successfully (3593 jobs).
```

`/home/souvik/.elan/bin/lake env lean mem/FictionetCore.lean`, from this
directory, exited one. Its output was:

```text
mem/FictionetCore.lean:1050:5: error: stuck at solving universe constraint
  ?u.30 + 1 =?= max ?u.32 (?u.33 + 1)
while trying to unify
  (s : ?m.31) → Option.{?u.33} (?m.32 s) : Sort (max ?u.32 (?u.33 + 1))
with
  (s : ?m.31) → Option.{?u.33} (?m.32 s) : Sort (max ?u.32 (?u.33 + 1))
mem/FictionetCore.lean:1050:2: error: stuck at solving universe constraint
  ?u.30 + 1 =?= max ?u.32 (?u.33 + 1)
while trying to unify
  (s : ?m.31) → Option.{?u.33} (?m.32 s) : Sort (max ?u.32 (?u.33 + 1))
with
  (s : ?m.31) → Option.{?u.33} (?m.32 s) : Sort (max ?u.32 (?u.33 + 1))
mem/FictionetCore.lean:2266:22: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2266:43: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2270:24: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2267:5: error: expected a product type, got
  ?m.20
mem/FictionetCore.lean:2285:22: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2285:43: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2287:61: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2297:33: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2286:5: error: expected a product type, got
  ?m.54
mem/FictionetCore.lean:2321:22: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2321:43: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2326:11: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2333:45: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2333:66: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2335:29: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2334:5: error: expected a product type, got
  ?m.1
mem/FictionetCore.lean:2355:16: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2356:39: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2356:54: error(lean.invalidField): Invalid field `packet`: The environment does not contain `fictionet_core.mem.Mem.packet`, so it is not possible to project the field `packet` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2357:8: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2373:34: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2358:5: error: expected a product type, got
  ?m.30
mem/FictionetCore.lean:2381:16: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2382:39: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2382:54: error(lean.invalidField): Invalid field `packet`: The environment does not contain `fictionet_core.mem.Mem.packet`, so it is not possible to project the field `packet` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2383:8: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2385:29: error(lean.invalidField): Invalid field `packet`: The environment does not contain `fictionet_core.mem.Mem.packet`, so it is not possible to project the field `packet` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2384:5: error: expected a product type, got
  ?m.1
mem/FictionetCore.lean:2426:5: error: expected a product type, got
  core.ops.control_flow.ControlFlow (Option Never) (table.Table Buffer)
mem/FictionetCore.lean:2459:5: error: expected a product type, got
  core.ops.control_flow.ControlFlow (Option Never) (table.Table Buffer)
mem/FictionetCore.lean:2497:4: error: Type mismatch
  CoreOpsFunctionFnOnceTupleMut0SlabBool.call_once
has type
  closure → Slab → Result (Bool × Slab)
but is expected to have type
  closure → Slab → Result Bool
mem/FictionetCore.lean:2623:5: error: expected a product type, got
  core.ops.control_flow.ControlFlow (Option Never) Record
mem/FictionetCore.lean:2726:13: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2730:22: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2738:28: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2738:58: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2738:68: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2739:9: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2741:24: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2740:5: error: expected a product type, got
  ?m.1
mem/FictionetCore.lean:2735:2: warning: declaration uses `sorry`
mem/FictionetCore.lean:2753:14: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2753:25: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2756:31: error(lean.invalidField): Invalid field `packet`: The environment does not contain `fictionet_core.mem.Mem.packet`, so it is not possible to project the field `packet` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2750:2: warning: declaration uses `sorry`
mem/FictionetCore.lean:2764:18: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2769:29: error(lean.invalidField): Invalid field `packet`: The environment does not contain `fictionet_core.mem.Mem.packet`, so it is not possible to project the field `packet` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2765:5: error: expected a product type, got
  ?m.24
mem/FictionetCore.lean:3077:14: error(lean.invalidField): Invalid field `AccountId`: The environment does not contain `fictionet_core.mem.Mem.AccountId`, so it is not possible to project the field `AccountId` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3078:21: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3086:57: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3087:31: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3091:18: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3092:18: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3094:6: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3099:4: warning: declaration uses `sorry`
mem/FictionetCore.lean:3139:23: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3139:45: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3142:24: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3145:16: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3668:5: error: expected a product type, got
  core.ops.control_flow.ControlFlow (Option Never) Slab
mem/FictionetCore.lean:3853:4: error: Type mismatch
  CoreOpsFunctionFnOnceTupleTupleU32UsizeUsizeBool.call_once
has type
  closure → U32 × Usize × Usize → Result (Bool × closure)
but is expected to have type
  closure → U32 × Usize × Usize → Result Bool
mem/FictionetCore.lean:3861:5: error: expected a product type, got
  Bool
mem/FictionetCore.lean:3924:22: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3924:36: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3926:6: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3963:50: error(lean.invalidField): Invalid field `AccountId`: The environment does not contain `fictionet_core.mem.Mem.AccountId`, so it is not possible to project the field `AccountId` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3964:21: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3966:22: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3965:5: error: expected a product type, got
  ?m.1
mem/FictionetCore.lean:3975:4: warning: declaration uses `sorry`
mem/FictionetCore.lean:6299:5: error: expected a product type, got
  Option (Slice U8)
```

The warnings above are Lean error recovery, not literal unfinished proofs
in the generated text. In particular, absence of a literal unfinished proof
term is insufficient when elaboration fails.

Rust formatting was checked without changing another job's source:

```sh
CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo fmt -p fictionet-core -- --check
```

Exit zero, with no output. The required formatting command was also run:

```sh
CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo fmt -p fictionet-core
```

Exit zero, with no output or source changes. No other Cargo build or test was
required for this proof-only job, and none was run.

After removing the generated local Lake dependency checkout, manifest,
and intermediate LLBC files, the requested command was run from the root:

```sh
grep -rn "sorry\|axiom\|admit" verification/aeneas/core --include=*.lean
```

Exit zero. Its entire output follows. Every match is an unchanged generated
opaque declaration; no handwritten assumption was introduced.

```text
verification/aeneas/core/over/FictionetCore.lean:88:axiom mem.Path : Type
verification/aeneas/core/over/FictionetCore.lean:93:axiom mem.AccountId : Type
verification/aeneas/core/over/FictionetCore.lean:233:axiom mem.Mem : Type
verification/aeneas/core/mem/FictionetCore.lean:31:axiom Isize.Insts.CoreHashHash.hash
verification/aeneas/core/mem/FictionetCore.lean:39:axiom U32.Insts.CoreHashHash.hash
verification/aeneas/core/mem/FictionetCore.lean:47:axiom core.mem.maybe_uninit.MaybeUninit (T : Type _) : Type
verification/aeneas/core/mem/FictionetCore.lean:54:axiom core.mem.size_of (T : Type _) : Result Std.Usize
verification/aeneas/core/mem/FictionetCore.lean:61:axiom core.mem.take
verification/aeneas/core/mem/FictionetCore.lean:70:axiom core.num.Usize.saturating_mul
verification/aeneas/core/mem/FictionetCore.lean:98:axiom core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound
verification/aeneas/core/mem/FictionetCore.lean:107:axiom core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound
verification/aeneas/core/mem/FictionetCore.lean:126:axiom core.option.Option.Insts.CoreFmtDebug.fmt
verification/aeneas/core/mem/FictionetCore.lean:145:axiom core.option.Option.is_none_or
verification/aeneas/core/mem/FictionetCore.lean:155:axiom core.option.Option.as_ref {T : Type _} : Option T → Result (Option T)
verification/aeneas/core/mem/FictionetCore.lean:162:axiom core.option.Option.as_mut
verification/aeneas/core/mem/FictionetCore.lean:170:axiom core.option.Option.unwrap_or_default
verification/aeneas/core/mem/FictionetCore.lean:179:axiom core.option.Option.map_or
verification/aeneas/core/mem/FictionetCore.lean:189:axiom core.option.Option.and_then
verification/aeneas/core/mem/FictionetCore.lean:199:axiom core.option.Option.filter
verification/aeneas/core/mem/FictionetCore.lean:210:axiom core.option.Option.Insts.CoreCmpPartialEqOption.eq
verification/aeneas/core/mem/FictionetCore.lean:233:axiom core.option.Option.Insts.CoreOpsTry_traitTry.branch
verification/aeneas/core/mem/FictionetCore.lean:243:axiom
verification/aeneas/core/mem/FictionetCore.lean:252:axiom core.result.Result.is_err
verification/aeneas/core/mem/FictionetCore.lean:260:axiom core.result.Result.ok
verification/aeneas/core/mem/FictionetCore.lean:280:axiom core.slice.Slice.first {T : Type _} : Slice T → Result (Option T)
verification/aeneas/core/mem/FictionetCore.lean:287:axiom core.slice.Slice.sort_unstable
verification/aeneas/core/mem/FictionetCore.lean:295:axiom core.slice.Slice.rotate_left
verification/aeneas/core/mem/FictionetCore.lean:303:axiom core.slice.Slice.rotate_right
verification/aeneas/core/mem/FictionetCore.lean:311:axiom core.slice.Slice.copy_within
verification/aeneas/core/mem/FictionetCore.lean:322:axiom Mut0Slice.Insts.CoreDefaultDefault.default
verification/aeneas/core/mem/FictionetCore.lean:330:axiom TupleWVUT.Insts.CoreCmpOrd.cmp
verification/aeneas/core/mem/FictionetCore.lean:342:axiom TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.partial_cmp
verification/aeneas/core/mem/FictionetCore.lean:355:axiom TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.ne
verification/aeneas/core/mem/FictionetCore.lean:368:axiom TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.eq
verification/aeneas/core/mem/FictionetCore.lean:449:axiom Pair.Insts.CoreCmpPartialEqPair.ne
verification/aeneas/core/mem/FictionetCore.lean:459:axiom Pair.Insts.CoreCmpPartialEqPair.eq
verification/aeneas/core/mem/FictionetCore.lean:480:axiom alloc.collections.TryReserveError : Type
verification/aeneas/core/mem/FictionetCore.lean:487:axiom alloc.vec.Vec.try_reserve
verification/aeneas/core/mem/FictionetCore.lean:497:axiom alloc.vec.Vec.try_reserve_exact
verification/aeneas/core/mem/FictionetCore.lean:507:axiom alloc.vec.Vec.swap_remove
verification/aeneas/core/mem/FictionetCore.lean:516:axiom alloc.vec.Vec.remove
verification/aeneas/core/mem/FictionetCore.lean:525:axiom alloc.vec.Vec.pop
verification/aeneas/core/mem/FictionetCore.lean:534:axiom alloc.vec.Vec.clear
verification/aeneas/core/mem/FictionetCore.lean:543:axiom alloc.vec.Vec.Insts.CoreDefaultDefault.default
```

The declaration starting at allocator line 243 is
`core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual`.
The three Over opaques are memory types only. The allocator opaques also
include operations on vectors, options, slices, and allocation; their behavior
has not been specified or proved here. Generated declarations are not a proof
of the standard-library contracts needed for allocator transitions.

What did not fit:

- The allocator's unmodified extraction fails at the locations printed above.
  At line 1050 it cannot infer the universe of the back function generated
  for `core/src/mem/packet.rs:63` (`Packet::parts_mut`). In functions such as
  `core/src/mem/table.rs:97` (`Table::pay`), the Rust parameter `mem` becomes
  a Lean variable that shadows the module `mem`. At line 2497, the mutable
  closure from `core/src/mem.rs:1116` returns `Bool × Slab`, but the generated
  function dictionary expects `Bool`; line 3853 has the corresponding problem
  for the closure at `core/src/mem.rs:1513`. The error at line 6299 is in the
  actual `bytes_mut` transition. Fixes belong in the translator/backend or
  the owning memory job, followed by fresh extraction. No extracted function
  was edited, hidden, replaced, or made opaque to get a successful build.
- Accounting must count `max(child.used, child.aside)` for each direct child,
  as `Account::due` and `audit_nesting` do (`core/src/mem.rs:503,2028`). A sum
  of child `used` alone is false: `heap(128)` followed by `open(root,128,128)`
  charges the root 128 while the child holds zero, with no records or plain
  charge. The property matching the documented audit includes reservations.
- The allocator cannot guarantee permanent rejection of invalidated buffers
  over arbitrary client traces. Record generations wrap at
  `core/src/mem.rs:1111`. Starting with `heap(128)`, open an unreserved child,
  grant it a small buffer, append a byte, and retain that buffer while closing
  its account. Closing retires the record without consuming the caller's
  buffer (`close_leaf`, line 1557). Reuse the same free record by granting
  and freeing a root buffer another `2^32 - 1` times. Then grant a fresh root
  buffer and append a byte. The retained old buffer and fresh buffer have
  the same record and generation. `take_record` preserves the generation
  (line 901), `hold` uses it (line 933), and `record` accepts both (line 1280).
  The record has a singleton share ring, so both handles pass `bytes_mut`
  (line 1700) for the same nonempty span. This is duplicate writable buffer
  authority, not two simultaneously borrowed Rust mutable slices. This is
  a source inspection counterexample, not a Lean theorem or an executed
  multi-billion-operation test. A theorem that excludes the old handle using
  an external ownership predicate must state that restriction; it does not
  prove that the API rejects the old handle. The memory owner must resolve
  generation exhaustion or approve that restriction before an unconditional
  handle-level ownership theorem can be claimed.

The requested theorems, in plain words, remain:

- Over preserves the ownership and order of everything carried between its
  two children, delivering each emitted item exactly once, and never asks
  a child that takes no data to accept data. Facts are always accepted.
  This theorem has not been stated or checked in Lean. Necessary child
  contracts are successful steps on legal inputs; no output on non-pull
  inputs; output only in the pulled direction; responses respecting the pull
  selector, including facts-only for `Nothing`; truthful advertisements valid
  until the child's next step; whole-input acceptance; and each child's own
  ownership and ordering guarantees. The environment must initialize with
  `Time`, respect outer advertisements, and not mutate public child fields
  behind the cached advertisements. Order is per selected key on keyed sides.
  Eventual delivery additionally needs child progress and continued stepping;
  finite-step conservation does not establish liveness.
- Every allocator operation preserves the representation and ledger: each
  account's used count equals its record spans plus its plain count plus its
  children's dues, counting every shared holder, and overlapping holdings
  cannot write shared bytes. No transition, initialization, or trace induction
  theorem has been checked. A proof must cover allocation success and failure,
  sharing, splitting, transfer, freeing, closure, waiter readiness, and
  reclamation on the actual extracted definitions. It needs a precise initial
  representation invariant and client ownership discipline; the generation
  issue above prevents silently equating that discipline with API validation.
  Using all of `audit() = Ok` as the invariant additionally requires handling
  heap failure: `grant` may fail despite account room, and `alloc` can enqueue
  a waiter that `audit_line` rejects for fitting already (line 2265).

Nothing is proved by assuming its own preservation. No allocator transition
contract, overlap property, or composition result was postulated here.

The merged composition source no longer has the duplicate trait-dictionary
failure described by the old report. Changes to `over.rs`, `machine.rs`, or
their contracts require re-extracting Over and proving the changed routing,
carry, and cache obligations; its current step carries up once, then down
once, with no settlement loop. Its extraction treats memory as opaque, so
allocator implementation changes alone do not prove or invalidate a memory
invariant there. Memory layout, interface, or transition changes require
re-extracting the allocator and rechecking every affected representation and
transition lemma. Changes to fact handling in `Either` require a child proof
for that implementation; `Over` alone cannot prove the chooser's behavior.

Both requested theorems and the allocator Lean build remain unfinished.
All changes are confined to this directory. No changes to another job's
source files, no new scripts, and no compatibility code were added.
