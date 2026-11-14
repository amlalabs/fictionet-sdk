# World step trial

## Two design points for the theorem

Two things stand between the world's code and a theorem for `World::step`
whatever the core looks like. Both were checked with small Verus programs
of the same shape.

1. A proc's step is code Verus does not check, given `&mut Env`. A type
   invariant on `Env`, kept by each of its methods, verifies. But after
   the step returns, Verus cannot tell that the `Env` still holds the same
   `&mut Core` it was made with: nothing Verus sees rules out the step
   putting another `Env` in its place, although no public constructor
   lets it. So no fact about the world's core survives a proc's step. The
   way through is a decision: a contract on the `Step` trait that the
   procs are trusted to keep, or a change in how a step reaches the core.
2. `step_one`'s `debug_assert!` that a proc which called `again()` did
   work is a proof obligation in Verus, like every assertion. It is a
   fact about the proc's code, which Verus does not check, so it cannot be
   proved for every proc.

Both are settled now. The first by a decision: `Step::step` and
`Step::cancel` carry a trusted contract that a step keeps the env's
core as every call keeps it and leaves the env where it was made (see
"Trust boundary" in [README.md](README.md)). The second by a change in
the world: a proc that calls `again()` in a step that did no work is
ended with a `Misstep`, which `step_one` returns, so there is no
assertion about the proc's code left to prove.

## The original trial

The requested World theorem was not proved. The trial reaches Verus's
translation of the shipping types, then stops before SMT verification. The
reported unsupported types are missing from the verification interface; this
does not establish that Verus cannot support their Rust implementations.

Run the trial with `cargo xtask verus world`, using the capped invocation in
the [trial README](README.md). Cargo Verus reads the ordinary `src/lib.rs`
entry and the real dependency graph. There is no copied World, replacement
container, or alternate step implementation. The normal growing containers
are selected, without `cfg(kani)` or a fixed state-space bound.

## Source and specifications

The step specification in [world/world.rs](world/world.rs) reads the actual
ready queue and deadline. It is attached to `World::step` as a postcondition
conditional on returning `Ok`. The actual `deadline` method has a generated
specification and a return-value correspondence obligation. This is an
attempted contract, not a verified observation of the ready queue or wake
set: the container methods still need specification interfaces.

The wake specification in [world/world.rs](world/world.rs) is attached to the
actual `wake_at` method. It states that success is equivalent to a request
strictly after the current time; refusal preserves the declared wake;
acceptance retains the earlier of the previous wake and requested time;
and refusal returns the requested and current timestamps. It does not state
a frame condition for every other field of `Env`.

[world/world.rs](world/world.rs) also supplies specification ordering for
the real `Instant` type through Verus's `PartialOrdSpec` interface. This
makes the intended ordering expressible without substituting integer
timestamps. It does not establish the missing representation and
comparison contracts for `Instant` and its `Duration` field.

Verification annotations also select `World::advance`, `step_one`,
`Core::next_ready`, `fire`, `first_wake`, `clear_waits`, `install`, and the
ready-queue helper, together with their immediate World, Core, proc, wake,
declaration, and Env types. All these executable bodies remain unchanged.
The annotations are active only with both `verus_keep_ghost` and
`verus_world`; normal SDK builds require no Verus dependency.

## Observed boundary

After correcting tool invocation and annotation setup, the final World run
took 38.667 seconds of runner wall time, including dependency rebuilding and
workstation contention. Verus reported 20.140 seconds internally, including
2.891 seconds in Rust and 0.644 seconds importing verification metadata.
It reached source translation and reported eleven errors, without running
SMT verification. Cargo exited with status 101. These are failed trial
times, not proof times.

The diagnostics named the real `fictionet_buf::Id`, `Arena`, `Fifo`, and
`Seq` as unsupported types in the current verification interface. They also
reported ignored supporting SDK types: `Instant`, `BudgetId`, `Budgets`,
`Room`, `Link`, `Attached`, and `Asked`. Ignored local types need annotations
or explicit opaque declarations; external containers need declarations and
contracts for their operations. These are distinct tasks, and neither error
category is evidence that a data structure or Rust feature is generally
unsupported by Verus.

Earlier runs exposed missing Verus prelude imports, missing specification
ordering, and attribute macro expansion issues. Those were setup errors and
were corrected. They are not counted as evidence about the algorithms.

No World theorem, no `wake_at` theorem, and no assertion-discharge result
was produced. In particular, the existing runtime assertions at the end of
`World::step` were not taken as assumptions proving their own conditions.

## Trust and remaining work

No World target method is marked `external_body`, and the trial adds no
assumed callback or container method contract. Rust compilation of a
dependency does not verify that dependency. The bundled Verus standard
library supplies its existing specifications, but the trial does not yet
produce a theorem using them.

The next implementation work is to connect the shipping container and time
types to usable specifications. A trusted interface would need to state
the actual behaviors of lookup, mutable lookup, iteration, queue removal,
insertion, and length, including preservation of other entries and arena
generation identity. Such interfaces would be additional explicit trust,
unless their implementations were also verified.

The World proof then needs an invariant saying that every remaining wake
is later than the current time. Firing must establish it after a clock
advance; clearing waits and retirement must preserve it; installation must
preserve it using a valid declaration. The ready-queue proof must establish
that `next_ready` returning `None` leaves the queue empty even when queued
procs have retired.

An arbitrary proc receives `&mut Env` through `Step::step`. A modular proof
must carry a callback contract or a private Env invariant that preserves
the core time and permits only future declared wakes. Every relevant Env
operation, spawned proc, and cancellation path must preserve that contract.
This obligation was not silently assumed in the trial.

The requested theorem is partial correctness. It does not require a World
whose procs continually ready each other to terminate. Separately,
`Core::next_arming` increments a finite `u64`; a stronger proof of panic
freedom over arbitrary execution lengths would need to address that
arithmetic. This is an additional proof obligation, not a demonstrated
violation of the conditional step postcondition.

The measured result provides no successful solver throughput from which to
extrapolate the rest of the verification plan. The remaining scope is a
container and time specification interface, callback and framing contracts,
and invariants for wake firing, queue draining, installation, and retirement.
It is more than adding postconditions to the three public step methods.
Verifying the containers themselves would be a further project rather than
an assumption that source inclusion has already discharged.
