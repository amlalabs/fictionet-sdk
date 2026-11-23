# Seeded mutants

`cargo xtask mutants` checks that the theorems constrain the shipped Rust.
Each `*.patch` file here is one small change to a translated crate that
breaks one RFC rule, with the theorems that must stop proving once the
change is made. For each mutant the command:

1. makes a fresh detached worktree of the base commit (`--base`, default
   `HEAD`) and applies the patch;
2. compiles the crate (`cargo build -p fictionet-<crate>`);
3. translates it (`cargo xtask aeneas <crate>`) and checks the translation:
   it must declare no `axiom`, and it must differ from the base's (a patch
   the translation does not see proves nothing);
4. builds the Lean packages the patch names, with their RFC acceptance
   files (`Acceptance.lean`);
5. reads the build log and decides.

The unmutated base is built at the same time, once, with a report added to
each package for each theorem named (`Closure.lean`, once as
`MutantsClosure<package>`, and a module `MutantsClosure<package><n>` per
theorem that runs it): the theorem's module, the axioms it rests on
(Lean's three foundations only, or the run stops), and the source lines of
every declaration of this repository its statement or proof uses, directly
or through another one, outside the generated translations. Those lines are
the theorem's closure.

## Results

* **killed**: a Lean error falls inside the closure of a theorem the patch
  names, and the patch names a counterexample: an input the theorem's
  hypotheses allow on which the mutant breaks the rule, so the theorem's
  statement is false for the mutant. The table gives the theorem, the
  declaration that failed and the first line of the error. Errors a
  linter raises (a warning that `--wfail` makes an error, such as an unused
  `simp` argument) do not count: the proof still checks. A theorem whose RFC acceptance check fails also kills it.
* **not refuted**: a named theorem's proof breaks, but the patch names no
  counterexample. A proof that unfolds the translated code breaks on any
  change to its text, so a break alone does not show the statement false.
  This is what a mutant gets when the theorem's hypotheses exclude every
  input on which the rule breaks.
* **survived**: the build reached every named theorem and none failed. The
  proofs still build against the changed code: the theorems do not constrain
  what the patch changed. Each survivor is a finding.
* **invalid**: the patch does not apply, the crate does not compile, the
  crate does not translate, the translation declares an axiom, the
  translation is unchanged, or the generated Lean does not elaborate. An
  invalid mutant is neither killed nor survived.
* **inconclusive**: a named theorem's module was never built, because an
  error outside its closure stopped the build first, and no named theorem
  failed.

The command exits nonzero unless every mutant is killed.

The counterexample is a written claim, checked by reading the theorem's
statement and hypotheses. A Lean proof of the negation of the statement on
that input (check E1 of the acceptance proposal) would make it mechanical;
this harness does not build those. The table goes to
`<work>/results.md`, each step's log to `<work>/logs/<mutant>.<step>.log`,
and the base's to `<work>/logs/baseline.lake.<n>.log` (a build whose log comes
back without a whole report for every theorem is run again, up to three
times).

When a theorem's hypotheses exclude every input on which the rule breaks,
the mutant survives or is not refuted; that is a finding too (the theorem
assumes the rule instead of proving it).

## A mutant's file

```
rule: <the RFC rule the patch breaks, and how>
counterexample: <optional: an input the hypotheses allow on which the statement is false>
crate: <the crate, as cargo xtask aeneas names it: layer-tcp, proto-ip, core>
translate: <optional: another crate to translate again>
package: <a Lean package folder to build>          (one or more)
theorem: <a fully qualified theorem that must fail> (one or more)

diff --git a/... b/...
```

Make the patch with `git diff` of a one-line change in a clean tree. Keep the
change in a shape Aeneas translates (a comparison, a constant, one variable
for another of the same type), or the mutant comes back invalid.

## Running it

```
CARGO_TARGET_DIR=<dir> cargo xtask mutants [--base <revision>] [--work <folder>] [--trees <n>] [--keep] [<mutant>...]
```

* `--work`: where the worktrees, logs and `results.md` go
  (`$CARGO_TARGET_DIR/mutants`).
* `--trees`: how many worktrees build mutants at once, each taking the next
  mutant when it is done with one (default: one per mutant). Each worktree
  keeps its path from run to run, so a remote builder that keys its build
  folders by path reuses them.
* `--keep`: leave the worktrees in place.

Without runners every step runs here: cargo in the worktree, and
`lake build --wfail` followed by
`core/verification/rfc-acceptance/acceptance.sh` in each package. With
`XTASK_MUTANTS_CARGO` and `XTASK_MUTANTS_LAKE` set, each is a command that
gets the worktree first, then the cargo arguments or the package folders;
the workstation's lane scripts take exactly that form:

```
XTASK_MUTANTS_CARGO="bash .../force-all/lane-cargo.sh" \
XTASK_MUTANTS_LAKE="bash .../force-all/lane-lake.sh" \
CARGO_TARGET_DIR=... cargo xtask mutants --work .../mutants-run --trees 6
```

The mutants are never committed: each lives only in its throwaway worktree.
