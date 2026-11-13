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

Each of the three claims has two harnesses with different bounds.

- From empty: every order of three calls.
- With two free: every order of two calls, after three inserts and two
  removes. The removes take the first and the last value, in both
  orders. Three calls from empty never leave two slots free.

A call is an insert, a remove of a value that is there, or a remove
through an id that resolves to nothing. Which value is removed, and which
id is tried, are symbolic. Each claim is checked after the last call.
Every insert also checks that it took the lowest free slot. It reads the
free slots from the slots, not from the free list.

The order of calls is fixed in each run, so the arena's vectors have a
fixed length. In one formula, these did not fit the 12 GiB cap: four
calls from empty, a start with symbolic removes, and both starts
together. The kind of each of three calls left symbolic did fit, for the
count claim: 60 s and a 6.7 GiB peak, in a review run.

Every one of those runs starts its slots at generation zero. A seventh
harness starts one slot at any generation, the last one included.

A min-heap free list was tried, to make removes cheaper. With it, the
harnesses did not fit under the 12 GiB cap, so the free list stays
sorted.

The arena keeps its slots and its free list in [`Seq`]s
(`buf/src/store.rs`). Under Kani a `Seq` is an array of five places with
a length, in place of a `Vec`. The table gives each harness's time and
memory peak both ways. The harnesses also changed between the two runs:
over `Seq` they walk the orders one call at a time and take a loop bound
of 7, where over `Vec` they took 28.

| Harness | Bound | Claim | Over `Vec` | Over `Seq` |
| --- | --- | --- | --- | --- |
| `a_removed_id_never_resolves` | from empty | after a remove, `get`, `get_mut` and `remove` through the old id find nothing, even once its slot is reused | 72 s, 3.5 GB | 155 s, 5.4 GB |
| `a_removed_id_never_resolves_with_two_free` | with two free | the same | 331 s, 11.5 GB; a review run died at a 10 GiB cap | 493 s, 10.2 GB |
| `an_id_never_resolves_to_another_values_slot` | from empty | an id resolves only to the value its insert returned, and only while it is there; each value is reached by its own id | 65 s, 2.3 GB | 145 s, 5.4 GB |
| `an_id_never_resolves_to_another_values_slot_with_two_free` | with two free | the same | 162 s, 4.5 GB | 480 s, 9.9 GB |
| `live_matches_the_slots_in_use` | from empty | the count equals the slots holding a value, and the values put in and not taken out | 37 s, 2.2 GB | 87 s, 3.0 GB |
| `live_matches_the_slots_in_use_with_two_free` | with two free | the same | 118 s, 4.9 GB | 286 s, 6.7 GB |
| `a_removed_id_never_resolves_at_any_generation` | one slot at any generation, one remove, one insert | after a remove, the slot's generation is higher than the old id's, or the slot is not free; the old id then resolves to nothing | 5 s, 321 MB | 2 s, 195 MB |

All seven pass both ways. Every cover is satisfied where it can be
reached. The two-free covers are unreachable from empty, as they must
be.

Over `Seq`, only the any-generation harness meets the rule of 60 s and
4 GiB for a harness. The other six miss it, and each is slower than over
`Vec`. These harnesses walk every order of calls with the order fixed in
each run, so the `Vec` never grew by an amount the solver chose, which
is where an array form saves the most. Where the extra time goes was not
measured. The likely cost is the array form's scans: each insert into
the sorted free list, and each lookup by an index the solver picks, is a
condition on every one of the five places.

Controls. Each was made by hand, run once and put back. After each was
put back, the harnesses passed again. All but the last row ran over
`Vec`.

| Fault | Result |
| --- | --- |
| No generation bump in `remove` | Both removed-id harnesses fail: "a removed id resolved". |
| `insert` leaves the slot it takes on the free list | Both two-free harnesses fail on the value or the count. The ones from empty cannot see it. |
| `remove` pushes its index unsorted | `live_matches_the_slots_in_use_with_two_free` fails: "an insert did not take the lowest free slot". |
| The generation moves once, then stops (`next.min(1)`) | The any-generation harness fails on the rule, in 4 s. |
| The last generation wraps to zero (`wrapping_add`) | The any-generation harness fails on the rule, in 5 s. |
| No generation bump in `remove`, over `Seq` | `a_removed_id_never_resolves` fails: "a removed id resolved", 1 of 779 checks, in 74 s with a 4.5 GB peak. |

The first two controls ran before the lowest-slot check was added. The
times and peaks are from one run of each harness, one at a time. The
peak is the memory peak of the scope `cargo xtask kani` runs Kani in, as
systemd reports it when the scope ends. The heaviest harness peaks at
11.5 GB over `Vec` and 10.2 GB over `Seq`, close to the 12 GiB cap.

## Running

Run the area with `cargo xtask verify buf`; `cargo xtask verify buf kani`
runs the same production harnesses. The command discovers both crates
from their module inclusions and checks each harness separately. Run one
with `cargo xtask kani fictionet-buf lib arena::proofs::<harness>`.

The command fails overall. The empty-view harness and the seven arena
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
