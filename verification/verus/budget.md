# Budget ledger verification

These proofs held on the arena-based budget tree, at commit `5375c5986`.
The tree has since been rebuilt on indexed containers with a room rule,
and the proofs are open on it until they are carried over: see
[README.md](README.md).

The exact numeric update contracts passed over proved `fictionet-buf`
dependencies: ancestor charging, limit preservation, release, subtree
retirement and root transfers, under explicit caller conditions. Their
helper implementations and loop invariants are proved too. The old opaque
container declarations described below have been removed. Run
`cargo xtask verus budget`; current timings, coverage and assumptions are
recorded in [README.md](README.md).

The complete lifecycle theorem relating counts to owned holdings remains
open. Numeric refundability is not ownership or one-time release. Callers
still need to establish legal parents, a unique world root, valid transfers
and charge ownership across forks. These are not silently supplied by the
successful numeric contracts.

## Original trial

The remainder of this document records the original trial, before the
container contracts were added.

The entry is the shipping `fictionet` library, selected with
`cargo xtask verus budget`. Verus reads `src/world/budget.rs` through the
ordinary crate module tree and links the real `fictionet-buf` dependency.
There is no second implementation of charge, release, or retirement.
The run does not enable `cfg(kani)`: the arena and sequence use their normal
growing storage, so the existing `NODES` type parameter is not a bound on
this trial's state space.

The source has specifications enabled only when both `verus_keep_ghost` and
`verus_budget` are set, and verification attributes on the production methods. The
existing `core::NODES` constant is also made visible to Verus. Ordinary SDK
builds erase these items without a Verus dependency. No budget algorithm or
runtime representation was changed.

The verifier declares the real `fictionet_buf::Id`, `Arena`, and `Seq` types
opaque with `external_type_specification`. Their `external_body` attributes
apply only to datatype representations. They do not assume any method
contract or replace any container implementation. No target function body
is trusted or suppressed.

## The intended claim

The specifications describe finite mathematical maps of the actual `BudgetId`
and `Node` types and a sequence of owned holdings. They impose no fixed limit
on the number of nodes, holdings, or calls. An ancestry query follows at most
the map's number of live nodes. The ledger predicate requires a live root,
live parents, no parent cycle, every node under the root, every used count
equal to the sum of holdings in its subtree, and every used count at most its
limit.

`charged_tree` describes an exact increase on every ancestor and no change
elsewhere. `released_tree` describes the inverse change, including no change
for a stale node. `retired_tree` removes precisely the subtree and subtracts
the retired node's old total from each surviving ancestor, once. Stale
holdings no longer contribute to any live total. The per-node predicates also
preserve parent and limit fields.

These are intended contracts, not established theorems. In particular, this
trial has no verified or assumed projection from `Arena` to the mathematical
node map, and no ghost ownership relation connecting the holdings sequence
to the actual charges and queue-held bytes. The `charge` annotation connects
its successful return to the requested node and byte count, but that is only
one part of the intended contract. No proof of invariant preservation over
arbitrary call sequences is claimed.

## Necessary caller conditions

An unbounded induction would start with `new` and permit only calls that
preserve ownership and tree identity. `add` must receive a live parent when
creating any node after `new` has created the root. A charge may be returned
only once to the world that made it. `Fork` is valid when the entire world
and its holdings fork together; forking a charge in place does not create a
second paid holding.
The queue operations need the corresponding exact owned holdings relation.
Retirement must preserve the root while that world continues to operate.

`count_at_root` deliberately bypasses the room check. Its caller must prove
that the bytes are a transfer of existing holdings and that the resulting
root count fits `usize`. An unlimited root still uses a finite machine
integer. The claim also needs the arena's identity and capacity conditions:
live parent references remain valid, removed generations do not resolve to
new nodes, and an insertion does not exceed the arena's documented machine
capacity. Rebase and renumber are a separate operation on the whole world,
not arbitrary changes to identifiers between ledger calls.

These are obligations to prove at callers or carry as explicit preconditions.
They are not assumptions silently introduced by this trial.

## Runs

The final run through `cargo xtask verus budget` took 15.159 seconds wall
time. Verus reported 14.177 seconds total, including 2.664 seconds in Rust
checking and 0.127 seconds importing verification metadata. It exited with
status 101 before SMT verification. The remaining diagnostics name only
operations for which this trial has supplied no contract:

- `Arena::new`, `insert`, `get`, `len`, `get_mut`, `iter`, and `remove`.
- `Seq::new`, `push`, `len`, and `get`.
- `Option::is_some_and`, used in the root-count assertion.

The source and intended specifications passed Rust type checking on this
run, but their termination and proof obligations were not verified. There
was no successful proof of charge, release, retirement, or the ledger
invariant. The result is a negative adoption trial for the unannotated
container boundary, not evidence that Verus cannot express the tree
algorithm.

The first isolated run with the bundled `vstd` verification metadata imported
spent 23.178 seconds inside Verus and stopped at the unsupported external
`Id` and `Arena` datatypes. It performed no SMT verification. This established
a missing specification boundary, not an unsupported Rust algorithm. The
opaque declarations above were then added to continue past that boundary.
An intermediate run reached the same method boundary in 47.223 seconds,
alongside a specification visibility issue and an unannotated constant;
those source annotation issues were corrected before the final run.

Earlier attempts without the `vstd` metadata also rejected `Option`; that
was a tool invocation configuration error, not a limitation of Verus or of
the ledger. It is not counted as evidence about ledger verification.

## Remaining work

The direct ledger boundary uses seven arena operations: `new`, `insert`,
`get`, `get_mut`, `len`, `iter`, and `remove`. Retirement also uses `Seq::new`,
`push`, `len`, and `get`. A next trial could specify these real external
methods, clearly trusting their container contracts, or verify their
implementations in `fictionet-buf`. Mutable access must preserve other slots
while describing the final value of the borrowed slot. Iteration must cover
every live slot exactly once, and removal must preserve generation identity.

Only then can the production parent walks receive invariants relating their
visited ancestors to the exact count deltas. Retirement needs an invariant
for the intermediate ancestor refund and another for the two scans that
collect and remove the subtree. Initialization, child creation, charge
ownership, and the root transfer complete the induction. This is a container
and ownership specification effort, not a request for a larger solver bound.

The minimum implementation scope is thirteen annotated budget methods, six
parent-walk or subtree-scan loops, seven arena contracts, four sequence
contracts, and the holdings ownership relation. A calendar estimate cannot
be calibrated from a successful ledger proof in this trial, because none
has completed. Several days to a few weeks for an experienced Verus engineer
is a planning estimate for the ledger with explicitly trusted container
contracts, not a measured delivery time. Proving those container contracts
would add a separate work item.
