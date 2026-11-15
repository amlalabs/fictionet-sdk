Files deleted, committed alone before regeneration:

- `README.md`: 495 lines.
- `over/FictionetCore.lean`: 671 lines.
- `mem/FictionetCore.lean`: 7684 lines.

Files written, all under `verification/aeneas/core/`:

- `README.md`: 533 lines.
- `over/FictionetCore.lean`: 692 lines, generated unchanged by Aeneas.
- `mem/FictionetCore.lean`: 7462 lines, generated unchanged by Aeneas.

A temporary commit message file was written with the file tool and removed.
The existing extraction script, Lake configuration, and toolchain are retained.
No shipping source was changed.

Command output follows. No requested theorem is proved. The extraction
commands succeeded, but the allocator extraction fails Lean elaboration.
The successful default Lake target includes only Over, with no composition
theorem, so it does not meet the completion condition.

From the repository root:

```sh
bash verification/aeneas/core/extract.sh over
```

Exit zero. Terminal progress bars and color escapes omitted:

```text
   Compiling fictionet-derive v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core/derive)
   Compiling fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core/core)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.29s
[Info ] Imported: /home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core/verification/aeneas/core/over/fictionet_core.llbc
[Info ] Generated: /home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core/verification/aeneas/core/over/FictionetCore.lean
[Warn ] The crate contains extracted external, unknown definitions: we advise using the option -split-files to allow manually providing these definitions in separate files.
[Info ] Total execution time: 0.725869 seconds
```

```sh
bash verification/aeneas/core/extract.sh mem
```

Exit zero. Terminal progress bars and color escapes omitted:

```text
   Compiling fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core/core)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.27s
[Info ] Imported: /home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core/verification/aeneas/core/mem/fictionet_core.llbc
[Info ] Generated: /home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core/verification/aeneas/core/mem/FictionetCore.lean
[Warn ] The crate contains extracted external, unknown definitions: we advise using the option -split-files to allow manually providing these definitions in separate files.
[Info ] Total execution time: 4.776673 seconds
```

```sh
CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo fmt -p fictionet-core
```

Exit zero; no output. No source changes.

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
✔ [2/61] Built Cache.Cli (134ms)
✔ [4/61] Built Cache.Lean (187ms)
✔ [8/61] Built Cache.Cli:c.o (84ms)
✔ [9/61] Built Cache.Lean:c.o (104ms)
✔ [10/61] Built Cache.Env (128ms)
✔ [12/61] Built Cache.Env:c.o (76ms)
✔ [13/61] Built Cache.Infra (136ms)
✔ [15/61] Built Batteries.Tactic.OpenPrivate (365ms)
✔ [17/61] Built Cache.Infra:c.o (80ms)
✔ [18/61] Built Cache.Location (170ms)
✔ [20/61] Built Cache.Location:c.o (105ms)
✔ [21/61] Built Cache.IO (508ms)
✔ [23/61] Built Batteries.Tactic.OpenPrivate:c.o (461ms)
✔ [24/61] Built Cache.Hashing (216ms)
✔ [26/61] Built Cache.Hashing:c.o (254ms)
✔ [27/61] Built Cache.IO:c.o (688ms)
✔ [28/61] Built Cache.Requests (640ms)
✔ [30/61] Built Cache.Marker (140ms)
✔ [32/61] Built Cache.Marker:c.o (64ms)
✔ [33/61] Built Cache.Upload.Curl (154ms)
✔ [35/61] Built Cache.Upload.Rclone (164ms)
✔ [37/61] Built Cache.Query (185ms)
✔ [39/61] Built Cache.Upload.Curl:c.o (93ms)
✔ [40/61] Built Cache.Upload.Azure (153ms)
✔ [42/61] Built Cache.Upload.S3 (184ms)
✔ [44/61] Built Cache.Upload.Rclone:c.o (107ms)
✔ [45/61] Built Cache.Query:c.o (119ms)
✔ [46/61] Built Cache.Warning (191ms)
✔ [48/61] Built Cache.Upload.Azure:c.o (57ms)
✔ [49/61] Built Cache.Upload.Defs (151ms)
✔ [51/61] Built Cache.Upload.S3:c.o (125ms)
✔ [52/61] Built Cache.Warning:c.o (133ms)
✔ [53/61] Built Cache.Upload (121ms)
✔ [55/61] Built Cache.Upload.Defs:c.o (72ms)
✔ [56/61] Built Cache.Upload:c.o (54ms)
✔ [57/61] Built Cache.Requests:c.o (1.1s)
✔ [58/61] Built Cache.Main (336ms)
✔ [60/61] Built Cache.Main:c.o (402ms)
✔ [61/61] Built cache:exe (536ms)
Current branch: HEAD
Using cache from origin: (some leanprover-community/mathlib4)
Decompressing 9080 already-cached file(s) (1 already decompressed)
No files to download
Decompressed 9080 already-cached file(s)
Completed successfully in 12923 ms!
✔ [3591/3593] Built FictionetCore (1.0s)
Build completed successfully (3593 jobs).
```

```sh
/home/souvik/.elan/bin/lake env lean mem/FictionetCore.lean
```

Exit one. Complete output:

```text
mem/FictionetCore.lean:1044:5: error: stuck at solving universe constraint
  ?u.30 + 1 =?= max ?u.32 (?u.33 + 1)
while trying to unify
  (s : ?m.31) → Option.{?u.33} (?m.32 s) : Sort (max ?u.32 (?u.33 + 1))
with
  (s : ?m.31) → Option.{?u.33} (?m.32 s) : Sort (max ?u.32 (?u.33 + 1))
mem/FictionetCore.lean:1044:2: error: stuck at solving universe constraint
  ?u.30 + 1 =?= max ?u.32 (?u.33 + 1)
while trying to unify
  (s : ?m.31) → Option.{?u.33} (?m.32 s) : Sort (max ?u.32 (?u.33 + 1))
with
  (s : ?m.31) → Option.{?u.33} (?m.32 s) : Sort (max ?u.32 (?u.33 + 1))
mem/FictionetCore.lean:2255:22: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2255:43: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2259:24: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2256:5: error: expected a product type, got
  ?m.20
mem/FictionetCore.lean:2274:22: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2274:43: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2276:61: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2286:33: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2275:5: error: expected a product type, got
  ?m.54
mem/FictionetCore.lean:2310:22: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2310:43: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2315:11: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2322:45: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2322:66: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2324:29: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2323:5: error: expected a product type, got
  ?m.1
mem/FictionetCore.lean:2344:16: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2345:39: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2345:54: error(lean.invalidField): Invalid field `packet`: The environment does not contain `fictionet_core.mem.Mem.packet`, so it is not possible to project the field `packet` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2346:8: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2362:34: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2347:5: error: expected a product type, got
  ?m.30
mem/FictionetCore.lean:2370:16: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2371:39: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2371:54: error(lean.invalidField): Invalid field `packet`: The environment does not contain `fictionet_core.mem.Mem.packet`, so it is not possible to project the field `packet` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2372:8: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2374:29: error(lean.invalidField): Invalid field `packet`: The environment does not contain `fictionet_core.mem.Mem.packet`, so it is not possible to project the field `packet` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2373:5: error: expected a product type, got
  ?m.1
mem/FictionetCore.lean:2415:5: error: expected a product type, got
  core.ops.control_flow.ControlFlow (Option Never) (table.Table Buffer)
mem/FictionetCore.lean:2448:5: error: expected a product type, got
  core.ops.control_flow.ControlFlow (Option Never) (table.Table Buffer)
mem/FictionetCore.lean:2486:4: error: Type mismatch
  CoreOpsFunctionFnOnceTupleMut0SlabBool.call_once
has type
  closure → Slab → Result (Bool × Slab)
but is expected to have type
  closure → Slab → Result Bool
mem/FictionetCore.lean:2612:5: error: expected a product type, got
  core.ops.control_flow.ControlFlow (Option Never) Record
mem/FictionetCore.lean:2713:13: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2717:22: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2725:28: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2725:58: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2725:68: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2726:9: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2728:24: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2727:5: error: expected a product type, got
  ?m.1
mem/FictionetCore.lean:2722:2: warning: declaration uses `sorry`
mem/FictionetCore.lean:2740:14: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2740:25: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2743:31: error(lean.invalidField): Invalid field `packet`: The environment does not contain `fictionet_core.mem.Mem.packet`, so it is not possible to project the field `packet` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2737:2: warning: declaration uses `sorry`
mem/FictionetCore.lean:2751:18: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2756:29: error(lean.invalidField): Invalid field `packet`: The environment does not contain `fictionet_core.mem.Mem.packet`, so it is not possible to project the field `packet` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:2752:5: error: expected a product type, got
  ?m.24
mem/FictionetCore.lean:3064:14: error(lean.invalidField): Invalid field `AccountId`: The environment does not contain `fictionet_core.mem.Mem.AccountId`, so it is not possible to project the field `AccountId` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3065:21: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3073:57: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3074:31: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3078:18: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3079:18: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3081:6: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3086:4: warning: declaration uses `sorry`
mem/FictionetCore.lean:3126:23: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3126:45: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3129:24: error(lean.invalidField): Invalid field `table`: The environment does not contain `fictionet_core.mem.Mem.table`, so it is not possible to project the field `table` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3132:16: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3655:5: error: expected a product type, got
  core.ops.control_flow.ControlFlow (Option Never) Slab
mem/FictionetCore.lean:3840:4: error: Type mismatch
  CoreOpsFunctionFnOnceTupleTupleU32UsizeUsizeBool.call_once
has type
  closure → U32 × Usize × Usize → Result (Bool × closure)
but is expected to have type
  closure → U32 × Usize × Usize → Result Bool
mem/FictionetCore.lean:3848:5: error: expected a product type, got
  Bool
mem/FictionetCore.lean:3911:22: error(lean.invalidField): Invalid field `Buffer`: The environment does not contain `fictionet_core.mem.Mem.Buffer`, so it is not possible to project the field `Buffer` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3911:36: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3913:6: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3950:50: error(lean.invalidField): Invalid field `AccountId`: The environment does not contain `fictionet_core.mem.Mem.AccountId`, so it is not possible to project the field `AccountId` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3951:21: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3953:22: error(lean.invalidField): Invalid field `Mem`: The environment does not contain `fictionet_core.mem.Mem.Mem`, so it is not possible to project the field `Mem` from an expression
  mem
of type `Mem`
mem/FictionetCore.lean:3952:5: error: expected a product type, got
  ?m.1
mem/FictionetCore.lean:3962:4: warning: declaration uses `sorry`
mem/FictionetCore.lean:6078:5: error: expected a product type, got
  Option (Slice U8)
```

The warnings about unfinished declarations above arise during Lean error
recovery. They are not literal proof holes in the generated text. A clean
text search cannot establish verification when elaboration fails.

After removing this run's Lake artifacts, dependency checkout, manifest,
and intermediate extraction files, from the repository root:

```sh
grep -rn "sorry\|axiom\|admit" verification/aeneas/core --include=*.lean
```

Exit zero. All 43 matches are generated opaque declarations,
listed individually below. There are no handwritten axioms or theorems.
The unnamed declaration at allocator line 234 is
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
verification/aeneas/core/mem/FictionetCore.lean:170:axiom core.option.Option.map_or
verification/aeneas/core/mem/FictionetCore.lean:180:axiom core.option.Option.and_then
verification/aeneas/core/mem/FictionetCore.lean:190:axiom core.option.Option.filter
verification/aeneas/core/mem/FictionetCore.lean:201:axiom core.option.Option.Insts.CoreCmpPartialEqOption.eq
verification/aeneas/core/mem/FictionetCore.lean:224:axiom core.option.Option.Insts.CoreOpsTry_traitTry.branch
verification/aeneas/core/mem/FictionetCore.lean:234:axiom
verification/aeneas/core/mem/FictionetCore.lean:243:axiom core.result.Result.is_err
verification/aeneas/core/mem/FictionetCore.lean:251:axiom core.result.Result.ok
verification/aeneas/core/mem/FictionetCore.lean:271:axiom core.slice.Slice.first {T : Type _} : Slice T → Result (Option T)
verification/aeneas/core/mem/FictionetCore.lean:278:axiom core.slice.Slice.sort_unstable
verification/aeneas/core/mem/FictionetCore.lean:286:axiom core.slice.Slice.rotate_left
verification/aeneas/core/mem/FictionetCore.lean:294:axiom core.slice.Slice.rotate_right
verification/aeneas/core/mem/FictionetCore.lean:302:axiom core.slice.Slice.copy_within
verification/aeneas/core/mem/FictionetCore.lean:313:axiom Mut0Slice.Insts.CoreDefaultDefault.default
verification/aeneas/core/mem/FictionetCore.lean:321:axiom TupleWVUT.Insts.CoreCmpOrd.cmp
verification/aeneas/core/mem/FictionetCore.lean:333:axiom TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.partial_cmp
verification/aeneas/core/mem/FictionetCore.lean:346:axiom TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.ne
verification/aeneas/core/mem/FictionetCore.lean:359:axiom TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.eq
verification/aeneas/core/mem/FictionetCore.lean:440:axiom Pair.Insts.CoreCmpPartialEqPair.ne
verification/aeneas/core/mem/FictionetCore.lean:450:axiom Pair.Insts.CoreCmpPartialEqPair.eq
verification/aeneas/core/mem/FictionetCore.lean:471:axiom alloc.collections.TryReserveError : Type
verification/aeneas/core/mem/FictionetCore.lean:478:axiom alloc.vec.Vec.try_reserve
verification/aeneas/core/mem/FictionetCore.lean:488:axiom alloc.vec.Vec.try_reserve_exact
verification/aeneas/core/mem/FictionetCore.lean:498:axiom alloc.vec.Vec.swap_remove
verification/aeneas/core/mem/FictionetCore.lean:507:axiom alloc.vec.Vec.remove
verification/aeneas/core/mem/FictionetCore.lean:516:axiom alloc.vec.Vec.pop
verification/aeneas/core/mem/FictionetCore.lean:526:axiom MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
verification/aeneas/core/mem/FictionetCore.lean:537:axiom alloc.vec.Vec.Insts.CoreDefaultDefault.default
verification/aeneas/core/over/FictionetCore.lean:88:axiom mem.AccountId : Type
verification/aeneas/core/over/FictionetCore.lean:226:axiom mem.Mem : Type
verification/aeneas/core/over/FictionetCore.lean:241:axiom mem.Mem.contains
```

Additional check, before the report was extended with this output:

```sh
git diff --cached --check
```

Exit two:

```text
verification/aeneas/core/mem/FictionetCore.lean:2653: trailing whitespace.
+          { self2 with slabs := v, records := v1, free_record := i1 } 
```

This whitespace came from Aeneas. The extraction is retained unchanged.

What did not fit:

- The shipping allocator's translation does not typecheck. The first errors
  are in `Packet::parts_mut`, from `core/src/mem/packet.rs:63`.
  The generated back function for the empty-chain branch has unresolved
  universe constraints. The memory job or the pinned translator must
  resolve this before the allocator proof can be checked.
- Parameters named `mem` hide the generated Lean namespace in
  `core/src/mem/table.rs:97` (`Table::pay`) and other Table and Packet
  operations. Rename those parameters in the owning source, as Over
  already does, or fix name qualification in Aeneas.
- The closures in `core/src/mem.rs:1083` (`Mem::end`) and
  `core/src/mem.rs:1467` (`Mem::copy`) translate to mutable back functions
  incompatible with the generated function trait signatures. Replacing
  these source closures with direct control flow is a possible change
  for the memory job; its success still requires re-extraction and Lean
  checking.
- Mutable borrows through the question-mark operator fail in the generated
  `Mem::end` at Lean line 2612, `Mem::slice_mut` at 3655, and
  `Mem::bytes_mut` at 6078. Their source locations are
  `core/src/mem.rs:1065`, `1585`, and `1658`. Aeneas treats a
  control-flow or option value as a pair. These actual transitions must
  elaborate; hiding them as opaque or editing their generated semantics
  would not prove the requested shipping source.
- The old report's generation-wrap blocker is fixed in the shipping
  source: `Mem::end` and `close_leaf` use checked increments and retire
  exhausted entries. The fresh extraction includes those increments.
- The ledger must count each direct child's
  `max(child.used, child.aside)`, as `Account::due` and `audit_nesting`
  do. Counting only child usage is false after opening an empty child
  with a positive reservation. Each shared record contributes its own
  span to its holder's charge.
- A proof using the entire audit result would also need to handle heap
  failure: `alloc` can enqueue after `grant` fails despite sufficient
  account room, while `audit_line` rejects that unready waiter. This is
  separate from the requested charge and writing properties.
- The current `Either` has only two selected arms. It has no unchosen
  state over which to state the requested unchosen-fact property.
  The core composition job must supply the intended state and contract
  if that property is still required.
- The worktree source differs from the local `main` ref in retry routing:
  Over accepts targeted retries and Mem returns ready account identifiers.
  Extraction used this worktree's unchanged shipping files. It did not
  copy source from, or claim identity with, the older local ref.

Requested theorems and assumptions:

- Over: every value handed between the children is delivered once and in
  order; a child taking no data receives only facts; backpressured values
  remain with their giver. This is neither stated nor proved here.
  A composition proof would assume child steps succeed on legal inputs,
  consume the whole delivered input, produce no output on non-pull inputs,
  and answer pulls only in their requested direction and selector.
  In particular a facts-only pull returns only a fact. It would assume
  truthful advertisements until the next child step, each child's side
  ownership and order contracts, first initialization with Time, legal
  outer inputs, and no external mutation invalidating cached next states.
  For keyed sides order is per selected key. Eventual delivery needs
  continued stepping and child progress in addition to conservation.
  Fact handling inside a child such as Either needs that child's contract.
- Allocator: initialization and every allocation, share, split, adoption,
  free, close, waiter readiness, and reclamation transition preserve the
  ledger equation and prevent overlapping writing authority. Shared bytes
  stay read-only while held more than once. This is neither stated nor
  proved here. The proof must establish the account-tree, record-list,
  share-ring, slab-reference, free-list, waiter, and generation invariants
  from initialization and preserve them across the actual transitions.
  Its premises would require legal client ownership of handles within a
  world and verified semantics for the generated standard-library
  operations listed above. Transition preservation, ledger equality,
  stale-handle rejection, and overlap exclusion must be proved, not added
  as assumptions. No such assumptions were introduced.

After the other jobs merge, rerun the retained extraction commands above.
Changes to Over's carry functions, step order, selectors, cached next
states, initialization, or child contracts require rechecking the
composition proof obligations against that extraction. Changes to
allocator fields or transitions require rebuilding the representation
invariant and its affected transition lemmas, including sharing, transfer,
waiter-held buffers, closure, and slab reclamation. Retry changes require
updating account ancestry and ready-buffer ownership obligations.

Left: a compiling allocator extraction, both requested source proofs,
the intended unchosen-fact contract, and a Lake target that checks the
allocator and the proofs as well as Over. Work stopped at the extraction
boundary under the instruction to stop when a needed component does not
fit. No new script, checker, compatibility layer, or proof premise was added.
