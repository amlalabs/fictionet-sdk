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

The arena harnesses run every order of three calls, each an insert, a
remove of a value that is there, or a remove through an id that resolves
to nothing, with the value removed and the id tried left symbolic, and
check their claim after the last call. A get changes nothing, so the
check covers it. The order of calls is concrete so that the arena's
vectors have a fixed length in each run: with the kind of each call
symbolic, or with every order of four calls in one formula, CBMC ran out
of memory at the 12 GiB cap.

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
| `a_removed_id_never_resolves` | once a value is removed, `get`, `get_mut` and `remove` through its id find nothing, after any later calls, including an insert that reuses its slot (a cover shows that reuse is reached) | Passed, 26 s |
| `an_id_never_resolves_to_another_values_slot` | an id, given out or not, resolves only to the value whose insert returned that very id, and only while it is there; each value is reached by its own id | Passed, 31 s |
| `live_matches_the_slots_in_use` | the arena's count is the number of slots holding a value, and the number of values put in and not taken out | Passed, 20 s |
| `a_removed_id_never_resolves`, control | with the generation bump taken out of `Arena::remove`, by hand and once | Failed as it must: 1 of 664 checks, the assertion "a removed id resolved", in 19 s; with the bump put back it passed again |

Run the area with `cargo xtask verify buf`; `cargo xtask verify buf kani`
runs the same production harnesses. The command discovers both crates
from their module inclusions and checks each harness separately. Run one
with `cargo xtask kani fictionet-buf lib arena::proofs::<harness>`.

The command fails overall. The empty-view harness and the three arena
harnesses have passed. The others have never finished: the checksum and
recycling harnesses ran for
hours without a verdict, near the 12 GiB cap, and the rest were not run
to the end. No counterexample and no proof is claimed for any of them.

The recycling claim requires room for the backing and the free list
places. Its budget includes `slots * size_of::<Arc<Backing>>()`, matching
the pool's accounting on the target pointer width.

The randomized model test in `buf/src/tests.rs` covers what these bounded
sequences cannot: hundreds of calls over two budgets and a pool, checking
after each that every budget holds exactly one charge per backing it pays
for, that every view shows the bytes the model says, and that a refused
take changes nothing.
