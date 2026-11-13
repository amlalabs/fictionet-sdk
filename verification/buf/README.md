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

Each arena claim has two harnesses, with two bounds. One runs every
order of three calls from an empty arena. The other runs every order of
two calls after three inserts and then two removes, of the first and the
last value in both orders, which leave two slots free, so that an insert
must choose between them; three calls from empty never free two slots. A
call is an insert, a remove of a value that is there, or a remove
through an id that resolves to nothing, with the value removed and the
id tried left symbolic; the claim is checked after the last call. A get
changes nothing, so the check covers it. Within those same bounds, every
harness also checks at each insert that it takes the lowest free slot,
or a new slot when none is free, with the free slots read from the
slots themselves rather than from the free list. Covers show that an
insert after the start chose among two free slots and that an insert
took a slot freed before the last one, in the harnesses with two free
slots; in those from empty the same covers are unreachable, as they
must be. The order of calls is concrete
so that the arena's vectors have a fixed length in each run: with the
kind of each call symbolic, with four calls from empty, or with both
starts in one formula, CBMC ran out of memory at the 12 GiB cap.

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
| `a_removed_id_never_resolves` | over every order of three calls from empty: once a value is removed, `get`, `get_mut` and `remove` through its id find nothing, including after an insert reuses its slot (cover satisfied); every insert takes the lowest free slot | Passed, 65 s |
| `a_removed_id_never_resolves_with_two_free` | the same, over every order of two calls after two of three slots are freed (all three covers satisfied) | Passed, 269 s |
| `an_id_never_resolves_to_another_values_slot` | over every order of three calls from empty: an id, given out or not, resolves only to the value whose insert returned that very id, and only while it is there; each value is reached by its own id; every insert takes the lowest free slot (covers that `get` and `get_mut` resolve satisfied) | Passed, 45 s |
| `an_id_never_resolves_to_another_values_slot_with_two_free` | the same, over every order of two calls after two of three slots are freed (all four covers satisfied) | Passed, 133 s |
| `live_matches_the_slots_in_use` | over every order of three calls from empty: the arena's count is the number of slots holding a value, and the number of values put in and not taken out; every insert takes the lowest free slot | Passed, 29 s |
| `live_matches_the_slots_in_use_with_two_free` | the same, over every order of two calls after two of three slots are freed (both covers satisfied) | Passed, 97 s |
| control: no generation bump | the generation bump taken out of `Arena::remove`, by hand and once, run on both `a_removed_id_never_resolves` harnesses | Failed as it must, each on 1 check, the assertion "a removed id resolved": from empty 1 of 922 in 38 s, with two free 1 of 922 in 129 s. With the bump put back, both passed |
| control: a taken slot left free | `insert` made to leave the slot it takes on the free list (`free.last().copied()` for `free.pop()`), by hand and once, so the next insert overwrites a live value | Failed as it must: `an_id_never_resolves_to_another_values_slot_with_two_free` on "a value is not reached by its own id", 1 of 968 in 107 s, and `live_matches_the_slots_in_use_with_two_free` on "the count is not the slots in use", 1 of 933 in 3 s. Put back, both passed. The harnesses from empty cannot see it, which is why the start with two free slots exists. This control and the one above ran before the check that each insert takes the lowest free slot was added |
| control: free indices left unsorted | `remove` made to push its index on the free list unsorted (`free.push` for the binary search and `free.insert`), by hand and once, so an insert takes the slot freed last and not the lowest | Failed as it must: `live_matches_the_slots_in_use_with_two_free` on "an insert did not take the lowest free slot", 1 of 1018 in 3 s. Put back, all six arena harnesses passed with the check, the times above. Before the check, this mutation passed the harnesses with two free slots |

Run the area with `cargo xtask verify buf`; `cargo xtask verify buf kani`
runs the same production harnesses. The command discovers both crates
from their module inclusions and checks each harness separately. Run one
with `cargo xtask kani fictionet-buf lib arena::proofs::<harness>`.

The command fails overall. The empty-view harness and the six arena
harnesses have passed. The others have never finished: the checksum and
recycling harnesses ran for hours without a verdict, near the 12 GiB
cap, and the rest were not run to the end. No counterexample and no proof is claimed for any of them.

The recycling claim requires room for the backing and the free list
places. Its budget includes `slots * size_of::<Arc<Backing>>()`, matching
the pool's accounting on the target pointer width.

The randomized model test in `buf/src/tests.rs` covers what these bounded
sequences cannot: hundreds of calls over two budgets and a pool, checking
after each that every budget holds exactly one charge per backing it pays
for, that every view shows the bytes the model says, and that a refused
take changes nothing.
