# Core source proof status

Neither requested theorem is proved. Work stopped at the required first
source fix: the shipping allocator still wraps record generations. This
directory cannot repair that source under the instruction limiting writes
to `verification/aeneas/core/`. No public type or concept is needed for the
fix described below. No core file or generated Lean function was changed.

Files deleted: the previous `README.md`, 441 lines, committed alone before
this replacement was written.

Files written: this `README.md`, 495 lines. The extraction script,
Lake configuration, toolchain, and both generated Lean files are unchanged.
A temporary commit message file was written and removed.

The required commands were run sequentially. The full output is pasted
below. The default Lake target checks only Over, so its success does not
mean the allocator builds. The allocator check exits one.

From the repository root:

```sh
CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo fmt -p fictionet-core
```

Exit zero; no output and no source changes.

From `verification/aeneas/core/`:

```sh
/home/souvik/.elan/bin/lake build
```

Exit zero. Complete output:

```text
info: coreProofs: no previous manifest, creating one from scratch
info: toolchain not updated; already up-to-date
info: mathlib: materializing new dependency
info: mathlib: fetching revision '9d581dfff2e41de989072ea63abf3daf69311520' from https://github.com/leanprover-community/mathlib4.git
info: mathlib: checking out revision '9d581dfff2e41de989072ea63abf3daf69311520'
info: plausible: materializing new dependency
info: plausible: fetching revision '129d1ba9a16bc0660f46c79e9fb041ef5d5d80de' from https://github.com/leanprover-community/plausible
info: plausible: checking out revision '129d1ba9a16bc0660f46c79e9fb041ef5d5d80de'
info: LeanSearchClient: materializing new dependency
info: LeanSearchClient: fetching revision 'c61286b7b63cbfd563b28e11e81d0a18233a044a' from https://github.com/leanprover-community/LeanSearchClient
info: LeanSearchClient: checking out revision 'c61286b7b63cbfd563b28e11e81d0a18233a044a'
info: importGraph: materializing new dependency
info: importGraph: fetching revision 'b8cc5dd0a36233b88a6ed5a7dbf1207d09338c60' from https://github.com/leanprover-community/import-graph
info: importGraph: checking out revision 'b8cc5dd0a36233b88a6ed5a7dbf1207d09338c60'
info: proofwidgets: materializing new dependency
info: proofwidgets: fetching revision '16259c0d07d61ee37d999d05b5cf96338b8daa11' from https://github.com/leanprover-community/ProofWidgets4
info: proofwidgets: checking out revision '16259c0d07d61ee37d999d05b5cf96338b8daa11'
info: aesop: materializing new dependency
info: aesop: fetching revision '7d11bfa88558f8d3d90afdf6bd877ed70001498d' from https://github.com/leanprover-community/aesop
info: aesop: checking out revision '7d11bfa88558f8d3d90afdf6bd877ed70001498d'
info: Qq: materializing new dependency
info: Qq: fetching revision 'b0256621cb88178e9ad932a53633077b3029e621' from https://github.com/leanprover-community/quote4
info: Qq: checking out revision 'b0256621cb88178e9ad932a53633077b3029e621'
info: batteries: materializing new dependency
info: batteries: fetching revision 'd4c39b228d4a06f3b00748c2c445a7b9f056a6e3' from https://github.com/leanprover-community/batteries
info: batteries: checking out revision 'd4c39b228d4a06f3b00748c2c445a7b9f056a6e3'
info: Cli: materializing new dependency
info: Cli: fetching revision 'c09cb1e4f1e6e1c231a1175a12b681b075054a1b' from https://github.com/leanprover/lean4-cli
info: Cli: checking out revision 'c09cb1e4f1e6e1c231a1175a12b681b075054a1b'
info: mathlib: running post-update hooks
✔ [1/7] Built Cache.Cli (120ms)
✔ [3/7] Built Cache.Lean (147ms)
✔ [8/61] Built Cache.Cli:c.o (74ms)
✔ [9/61] Built Cache.Env (131ms)
✔ [11/61] Built Cache.Lean:c.o (96ms)
✔ [12/61] Built Cache.Infra (136ms)
✔ [14/61] Built Cache.Env:c.o (84ms)
✔ [15/61] Built Batteries.Tactic.OpenPrivate (351ms)
✔ [17/61] Built Cache.Infra:c.o (75ms)
✔ [18/61] Built Cache.Location (157ms)
✔ [20/61] Built Cache.Location:c.o (104ms)
✔ [21/61] Built Cache.IO (500ms)
✔ [23/61] Built Batteries.Tactic.OpenPrivate:c.o (450ms)
✔ [24/61] Built Cache.Hashing (216ms)
✔ [26/61] Built Cache.Hashing:c.o (259ms)
✔ [27/61] Built Cache.IO:c.o (669ms)
✔ [28/61] Built Cache.Requests (654ms)
✔ [30/61] Built Cache.Marker (137ms)
✔ [32/61] Built Cache.Marker:c.o (62ms)
✔ [33/61] Built Cache.Upload.Curl (146ms)
✔ [35/61] Built Cache.Upload.Rclone (161ms)
✔ [37/61] Built Cache.Query (175ms)
✔ [39/61] Built Cache.Upload.Azure (154ms)
✔ [41/61] Built Cache.Upload.Curl:c.o (90ms)
✔ [42/61] Built Cache.Upload.Rclone:c.o (109ms)
✔ [43/61] Built Cache.Query:c.o (117ms)
✔ [44/61] Built Cache.Upload.S3 (198ms)
✔ [46/61] Built Cache.Warning (198ms)
✔ [48/61] Built Cache.Upload.Azure:c.o (57ms)
✔ [49/61] Built Cache.Upload.Defs (153ms)
✔ [51/61] Built Cache.Upload.S3:c.o (129ms)
✔ [52/61] Built Cache.Warning:c.o (130ms)
✔ [53/61] Built Cache.Upload.Defs:c.o (70ms)
✔ [54/61] Built Cache.Upload (135ms)
✔ [56/61] Built Cache.Upload:c.o (51ms)
✔ [57/61] Built Cache.Main (335ms)
✔ [59/61] Built Cache.Requests:c.o (1.1s)
✔ [60/61] Built Cache.Main:c.o (395ms)
✔ [61/61] Built cache:exe (306ms)
Current branch: HEAD
Using cache from origin: (some leanprover-community/mathlib4)
Decompressing 9080 already-cached file(s) (1 already decompressed)
No files to download
Decompressed 9080 already-cached file(s)
Completed successfully in 15807 ms!
✔ [3591/3593] Built FictionetCore (989ms)
Build completed successfully (3593 jobs).
```

From the same directory:

```sh
/home/souvik/.elan/bin/lake env lean mem/FictionetCore.lean
```

Exit one. Complete captured output:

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

Lean's warnings about unfinished declarations above come from error recovery.
They do not occur literally in the generated source. A text search cannot
establish that a file with elaboration errors is verified.

After removing the Lake dependency checkout, build artifacts, and manifest
created by this run, from the repository root:

```sh
grep -rn "sorry\|axiom\|admit" verification/aeneas/core --include=*.lean
```

Exit zero. Every match below is a pre-existing generated opaque declaration.
There are 44 matches, no handwritten declarations, and no literal unfinished
proofs. The unnamed match at allocator line 243 declares
`core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual`.

```text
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
verification/aeneas/core/over/FictionetCore.lean:88:axiom mem.Path : Type
verification/aeneas/core/over/FictionetCore.lean:93:axiom mem.AccountId : Type
verification/aeneas/core/over/FictionetCore.lean:233:axiom mem.Mem : Type
```

What did not fit:

- `core/src/mem.rs:1111`, in `Mem::end`, still uses
  `record.life.wrapping_add(1)`. Retaining a child buffer across account
  closure leaves an invalid handle in the caller. Closing retires its record
  without consuming that handle (`close_leaf`, line 1557). Reusing and
  retiring the same record another `2^32 - 1` times wraps its generation to
  the retained handle's generation. A fresh grant then creates a second
  handle accepted by `record` (line 1280). Give both handles the same
  nonempty byte range: the record's singleton share ring lets both pass
  `bytes_mut` (line 1700). This is two buffer authorities for one writable
  byte, even though Rust borrows the returned mutable slices sequentially.
  This is a source inspection counterexample, not a checked Lean theorem
  or an executed multi-billion-operation test.
- The change needed in `Mem::end` is private: invalidate the record
  unconditionally, increment its generation with `checked_add`, and return
  it to `free_record` only when the increment succeeds. On exhaustion leave
  the record unused and off the free list, with `next = NONE`. Complete the
  existing slab reference and reclamation work in either case. Saturating
  the generation while continuing reuse would still permit stale handles.
  `audit_records` already skips unused records at line 1944. The memory
  owner must implement and verify this change in the shipping source, then
  regenerate the extraction. Account generations independently wrap in
  `close_leaf` at line 1570 and need review for stale account authority.
- The ledger equation must use each direct child's due,
  `max(child.used, child.aside)`, as `Account::due` (line 503) and
  `audit_nesting` (line 2028) do. A sum of child usage alone is false:
  opening an empty child with 128 reserved bytes charges its parent 128.
- The allocator extraction does not elaborate. The first error concerns
  the back function generated for `core/src/mem/packet.rs:63`
  (`Packet::parts_mut`). Parameters called `mem` shadow the Lean namespace,
  for example in `core/src/mem/table.rs:97` (`Table::pay`). The closures
  at `core/src/mem.rs:1116` and `core/src/mem.rs:1513` produce incompatible
  mutable closure signatures in the extraction. Control-flow and borrow
  errors also reach the actual `bytes_mut` transition at Lean line 6299.
  These require a working extraction of the shipping definitions: changes
  in the owning Rust files or in the pinned translator must precede new
  proofs. No extracted function was patched, replaced, hidden, or declared
  opaque to obtain a successful check.

The requested Over theorem, in plain words: every item crossing between the
children is delivered once and in order, and a child advertising no data
receives only facts. Nothing is lost while backpressured. This theorem
remains unstated and unproved. It would assume successful child steps on
legal inputs, whole-input acceptance, no output on non-pull inputs, output
only in the requested direction, and responses respecting the selector
(in particular facts-only for `Takes::Nothing`). It also needs truthful
advertisements through the next child step, each child's own ownership
and ordering contracts, initialization with `Time`, legal outer inputs,
and no external child mutations invalidating cached advertisements. Order
on keyed sides is per selected key. Eventual delivery additionally needs
child progress and continued stepping; it does not follow from finite-step
conservation alone. Fact delivery by an unchosen `Either` requires that
child's contract and proof.

The requested allocator theorem, in plain words: initialization and every
allocation, share, split, transfer, free, close, waiter readiness, and
reclamation transition preserve the ledger equation and exclusive writing
authority; overlapping shared spans are read-only. This theorem remains
unstated and unproved. It needs a representation invariant for account
trees, record lists, slab references, share rings, live handle generations,
waiters, and storage charges, and verified behavior for the extracted
standard-library operations listed above. Each shared record's span must
be counted for its holder. Client ownership discipline must account for
handles invalidated by close; assuming they can never validate again would
exclude the very generation fault the source must fix. No transition
preservation, child composition result, or overlap property was assumed.
A proof using all of `audit() = Ok` must also handle heap allocation
failure: `alloc` can enqueue after `grant` fails despite account room,
whereas `audit_line` rejects a waiter whose request already fits.

The existing rerun commands are retained:

```sh
bash verification/aeneas/core/extract.sh over
bash verification/aeneas/core/extract.sh mem
```

They were not rerun here: the shipping `mem.rs` and `over.rs` have no
difference from the merged source that produced the retained extractions,
and work stopped at the required source fix. Changes to `over.rs`,
`machine.rs`, or child contracts require re-extracting Over and rechecking
routing, selector, cache, ownership, and order obligations. Changes to
allocator layout or transitions require re-extracting memory and proving
the affected representation and transition lemmas. Retirement additionally
requires showing that exhausted records never reenter the free list and
stale handles never regain authority. Neither extraction command is itself
a proof.

Left: the source generation fix, a compiling allocator extraction, both
requested theorems, and a Lean build that actually includes the allocator
and the proofs. The default successful Over build does not satisfy those
requirements. No new script, checker, compatibility code, or proof
assumption was added.
