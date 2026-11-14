# Bytes and what pays for them

Kani harnesses over `fictionet-buf` (`buf/`): a `Chunk`'s cursor, its pieces
and its headroom, and how a `Pool` pays for its backings (`kani/mod.rs`,
compiled as a child of `buf/src/lib.rs`); and the checksum flags of the
core `Packet` (`kani/packet.rs`, a child of `src/packet.rs`, the only
module that can set a flag); and how an `Arena` resolves ids
(`kani/arena.rs`, a child of `buf/src/arena.rs`, so it can read the
slots). Every harness calls the production code through its API and stubs
nothing. Backings are four bytes, as in the layer proofs these came from:
a symbolic allocation size took the solver past the memory cap there.

| Harness | Claim | Status |
| --- | --- | --- |
| `empty_views_do_not_need_a_backing_or_a_charge` | empty views can be cloned, split and edited without storage or a charge | Passed |
| `a_chunk_cursor_keeps_the_rest_in_place` | for any four bytes, with or without a charge, two advances of any lengths that fit leave exactly the suffix; the charge stays whole and goes back on drop | Never finished |
| `a_chunk_cursor_never_passes_the_end` | advancing past the end panics | Never finished |
| `split_pieces_see_disjoint_bytes_of_one_backing` | a split at any point gives two pieces of one backing that see the two halves in order; editing either copies it out and leaves the other's bytes as they were | Never finished |
| `a_shared_chunk_edit_preserves_ownership_and_budget` | a copied edit is charged before it is made, leaves its sibling unchanged, and both charges go back when the pieces do | Never finished |
| `a_repay_pays_before_it_lets_go_and_a_refusal_changes_nothing` | `repay` charges the new budget before the old one lets go, whole or as a shared piece, and a refusal changes nothing | Never finished |
| `prepend_needs_room_and_uniqueness` | `prepend` succeeds exactly when the headroom holds the bytes and no other piece shares the backing; the cursor moves back by that much, the old bytes follow unchanged, and nothing is charged | Never finished |
| `a_pooled_backing_is_charged_to_one_budget_at_every_instant` | taken by either budget, admitted by either, shared or not, dropped in either order: after every step the budgets hold the pool's charge plus one slot while a piece lives, and a live chunk's charge is its capacity | Never finished |
| `recycle_happens_only_for_the_sole_owner` | with up to three pieces, made by cloning or splitting, the free list stays empty until the last piece is dropped | Never finished |
| `checksum_flags_clear_on_any_byte_change` | over any three steps of verifying, editing, editing the header and moving the packet, a flag is set only if the stack set it and no later edit could have changed what it covers | Never finished |

## Arena

The arena's claims are checked two ways. Kani checks one call at a time
on any state the calls can reach. The explorer checks every order of a
few calls from empty.

The three claims:

- a removed id never resolves;
- an id never resolves to another value's slot;
- the count matches the slots in use.

The arena keeps its slots and its free list in `Seq`s
(`buf/src/store.rs`). Under Kani a `Seq` is an array of five places with
a length, in place of a `Vec`.

### One call, in Kani

Each harness writes a state straight into the slots and the free list:
up to four slots, each at any generation, each full or empty. The state
follows the rules the arena keeps, so it is one the calls can reach:

- an empty slot has a generation above zero;
- the free list holds every empty slot below the last generation, and
  only empty slots, highest index first;
- an empty slot at the last generation may be on the free list or not;
- the count is the number of slots in use.

A slot's value is its own index. The harness then makes one call and
checks the claims after it. After every call the state must again follow
the rules, and no generation may go down.

| Harness | Call | What it checks | Time | Peak memory |
| --- | --- | --- | --- | --- |
| `an_insert_keeps_every_claim` | insert | the lowest free slot is taken, or a new one; the new id has that slot's generation and resolves to the new value; every other id resolves as before | 11 s | 957 MB |
| `a_remove_of_a_live_id_keeps_every_claim` | remove of a value that is there | the value comes back; the id then resolves to nothing; the slot's generation is higher than the id's, or the slot is not free; every other id resolves as before | 14 s | 1.0 GB |
| `a_remove_through_a_dead_id_changes_nothing` | remove through an id that resolves to nothing | nothing comes back, and nothing changes | 7 s | 318 MB |
| `a_get_finds_only_its_own_slots_value` | get and get_mut | an id finds a value only when its slot holds one at its generation, and then that slot's value | 2 s | 153 MB |
| `a_removed_id_never_resolves_at_any_generation` | remove then insert, on one slot at any generation | the rule above, and that the old id then resolves to nothing | 3 s | 171 MB |

All five pass, and every cover is satisfied. All are inside the limit of
60 s and 4 GiB for a harness.

| Fault, made by hand and run once | Result |
| --- | --- |
| No generation bump in `remove` | `a_remove_of_a_live_id_keeps_every_claim` fails: "a removed slot is free at a generation no higher than its old id's", in 20 s. |
| `insert` leaves the slot it takes on the free list | `an_insert_keeps_every_claim` fails: "the free list holds a slot that is not free", in 15 s. |
| `remove` pushes its index unsorted | `a_remove_of_a_live_id_keeps_every_claim` fails: "the free list is not highest index first", in 12 s. |
| The generation moves once, then stops (`next.min(1)`) | The any-generation harness fails on the rule: 1 of 572 checks, run over `Seq` in review. |
| The last generation wraps to zero (`wrapping_add`) | The any-generation harness fails on the rule: 1 of 559 checks, run over `Seq` in review. |

With each fault put back, the harnesses pass again.

### Every order of a few calls, in the explorer

`cargo xtask explore arena` runs the real arena from empty through every
order of up to seven calls. Each call is an insert, or a remove of the id
any earlier insert returned, whether its value is there or not. Beside it
runs a plain list of what each slot should hold, filled lowest index
first. On every state, a removed id must resolve to nothing, every other
id must resolve to its own value, and the count and the order of
`iter` must match the list. It holds: 356 states, 609 transitions, in
29 s with the build.

A state is the arena itself, its slots, generations, free list and count,
together with what the caller knows. A first version keyed states on the
caller's knowledge alone. Two orders of removes then reached one key, the
explorer kept only the first, and a free list kept first in, first out
passed. With the arena in the key, it fails.

The same faults, run once each against it:

| Fault | What the explorer reports |
| --- | --- |
| No generation bump | a removed id resolves, after five inserts, a remove and an insert |
| A taken slot left free | a value is lost to another, after four inserts, a remove and two inserts |
| Free list unsorted | the values come out in the wrong order, after four inserts, two removes and an insert |
| Free list first in, first out | the values come out in the wrong order, after four inserts, the third and then the first value removed, and an insert |

### What was measured on the way

The six harnesses that ran every order of calls in Kani are gone. Their
last numbers, as a record:

| Harness | Over `Vec` | Over `Seq` |
| --- | --- | --- |
| removed id, from empty | 72 s, 3.5 GB | 155 s, 5.4 GB |
| removed id, two slots free | 331 s, 11.5 GB | 493 s, 10.2 GB |
| another value's slot, from empty | 65 s, 2.3 GB | 145 s, 5.4 GB |
| another value's slot, two slots free | 162 s, 4.5 GB | 480 s, 9.9 GB |
| count, from empty | 37 s, 2.2 GB | 87 s, 3.0 GB |
| count, two slots free | 118 s, 4.9 GB | 286 s, 6.7 GB |

The one-call claim of the any-generation harness, three ways:

| Form | Steps | Verification time | Peak memory |
| --- | --- | --- | --- |
| `Vec` | 21,263 | 1.1 s | 321 MB |
| `Seq` of five places | 9,464 | 0.4 s | 195 MB |
| `Seq` of four places | 8,764 | 0.4 s | 170 MB |

The number of places costs little. On one call the arrays roughly halve
the formula. The ordering harnesses went the other way: they already
fixed the order of calls, so the `Vec` never grew by an amount the
solver chose, and every array scan was paid for at every step of every
order.

A change the review asked for was tried and reverted. It made the array
forms' loops stop at the length, not at the last place. The any-generation
harness went from 9,464 steps to 20,275, and from 195 MB to 269 MB. The
removed-id ordering harness, which had passed in 155 s, ran out of
memory at the 12 GiB cap. Kani often cannot see the length, so it
unrolls a loop to the length to the harness's bound. A loop over the
places it unrolls five times.

A min-heap free list was also tried, to make removes cheaper. With it,
the ordering harnesses did not fit under the 12 GiB cap, so the free
list stays sorted.

Times and peaks are from one run of each harness, one at a time. The
peak is the memory peak of the scope `cargo xtask kani` runs Kani in, as
systemd reports it when the scope ends.

## Running

Run the area with `cargo xtask verify buf`; `cargo xtask verify buf kani`
runs the same production harnesses. The command discovers both crates
from their module inclusions and checks each harness separately. Run one
with `cargo xtask kani --timeout-secs 300 fictionet-buf lib arena::proofs::<harness>`
(the removed-id ordering harness passed in 155 s, past the 60 s default). Run the
arena exploration with `cargo xtask explore arena`.

The command fails overall. The empty-view harness and the five arena
harnesses have passed. The others have never finished: the checksum and
recycling harnesses ran for hours without a verdict, near the 12 GiB
cap, and the rest were not run to the end. No counterexample and no
proof is claimed for any of them.

The recycling claim requires room for the backing and the free list
places. Its budget includes `slots * size_of::<Arc<Backing>>()`, matching
the pool's accounting on the target pointer width.

The randomized model test in `buf/src/tests.rs` covers what these bounded
sequences cannot: hundreds of calls over two budgets and a pool, checking
after each that every budget holds exactly one charge per backing it pays
for, that every view shows the bytes the model says, and that a refused
take changes nothing.

## Key audit baseline

These baselines ran on 2026-11-14 under the 6 GiB cap, after the Layer
contract and runner changes. The commit column names the merged source
with this audit series applied. Other bounds retain their earlier strength.

| Baseline | States | Transitions | Merges | Time | Verdict | Commit |
| --- | ---: | ---: | ---: | --- | --- | --- |
| arena through every order of seven calls | 356 | 609 | 254 | 3.86ms | Holds, key audited | 9fd7baa1f with these changes |
