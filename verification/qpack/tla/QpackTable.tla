------------------------------ MODULE QpackTable ------------------------------
(***************************************************************************)
(* One QPACK dynamic table's storage against the charge HTTP/3 takes for  *)
(* it: src/stdlib/protocols/qpack.rs, Table::set_capacity, Table::insert  *)
(* and Table::most_held, and src/stdlib/web/httpd/http3.rs, which charges *)
(* the decoder's most_held() once, when the connection starts, and the    *)
(* encoder's once, when the peer's SETTINGS arrive. Neither charge        *)
(* changes afterwards, and the table charges nothing per insert.          *)
(*                                                                         *)
(* One unit is 32 bytes: ENTRY_OVERHEAD, and size_of::<TableEntry>(), two *)
(* boxed slices. An entry's wire size is its payload plus one unit. The   *)
(* table's deque of entry slots grows from 0 to 4, then doubles, when an  *)
(* insert finds it full; the old and the new array are both held while   *)
(* it grows, and slots are never freed. An insert's name and value come  *)
(* from the caller's scratch and join the table as the entry is pushed.   *)
(*                                                                         *)
(* Each flag below is TRUE in the code; a *_without_<flag>.cfg sets one   *)
(* FALSE and must violate the invariant its first comment line names.     *)
(*   Reservation    http3.rs: the budget is charged most_held() first     *)
(*   SlotTerm       Table::most_held counts the slots, three times over   *)
(*   EvictFirst     Table::insert evicts to capacity - size before push   *)
(*   SizeCheck      Table::insert refuses an entry above the capacity     *)
(*   CapacityCheck  Table::set_capacity refuses one above the maximum     *)
(*                                                                         *)
(* QpackSync establishes which entries the encoder may evict; this model  *)
(* lets any be evicted.                                                    *)
(***************************************************************************)
EXTENDS Naturals, Sequences, Resources

CONSTANTS
    MaxCapacity,    \* the advertised SETTINGS_QPACK_MAX_TABLE_CAPACITY
    Payloads,       \* the payload sizes an insert may carry
    Reservation, SlotTerm, EvictFirst, SizeCheck, CapacityCheck

VARIABLES entries, capacity, slots, store
vars == <<entries, capacity, slots, store>>

RECURSIVE Payload(_)
Payload(q) == IF Len(q) = 0 THEN 0 ELSE Head(q) + Payload(Tail(q))
WireSize(q) == Payload(q) + Len(q)
Held == slots + Payload(entries)

\* Table::most_held: the payload a full table can carry, and three times
\* the most slots its entries can need.
RECURSIVE Pow2(_, _)
Pow2(n, p) == IF p >= n THEN p ELSE Pow2(n, 2 * p)
MaxEntries == MaxCapacity
MostHeld ==
    IF MaxEntries = 0 THEN 0
    ELSE MaxCapacity
         + (IF SlotTerm THEN 3 * Pow2(IF MaxEntries > 4 THEN MaxEntries ELSE 4, 1)
            ELSE 0)

\* Table::evict_to: the oldest entries go until the rest fit in room.
RECURSIVE Kept(_, _)
Kept(q, room) == IF Len(q) = 0 \/ WireSize(q) <= room THEN q ELSE Kept(Tail(q), room)

Init ==
    /\ entries = <<>>
    /\ capacity = 0
    /\ slots = 0
    /\ store = Store(IF Reservation THEN MostHeld ELSE 0)

SetCapacity(c) ==
    /\ CapacityCheck => c <= MaxCapacity
    /\ LET kept == Kept(entries, c)
       IN /\ entries' = kept
          /\ store' = Shrink(Begin(store), Payload(entries) - Payload(kept))
    /\ capacity' = c
    /\ UNCHANGED slots

Insert(n) ==
    LET size == n + 1
        room == IF size > capacity THEN 0 ELSE capacity - size
        kept == IF EvictFirst THEN Kept(entries, room) ELSE entries
        evicted == Shrink(Begin(store), Payload(entries) - Payload(kept))
        next == IF Len(kept) < slots THEN slots
                ELSE slots + (IF slots > 4 THEN slots ELSE 4)
        grown == IF next = slots THEN evicted ELSE Shrink(Grow(evicted, next), slots)
    IN /\ SizeCheck => size <= capacity
       /\ entries' = Append(kept, n)
       /\ slots' = next
       /\ store' = Grow(grown, n)
       /\ UNCHANGED capacity

Next ==
    \/ \E c \in 0..(MaxCapacity + 1) : SetCapacity(c)
    \/ \E n \in Payloads : Insert(n)

\* Bounds the exploration: an unchecked capacity keeps growing the table.
Bounded == Len(entries) <= MaxCapacity + 2

Spec == Init /\ [][Next]_vars

\* The charge covers every moment of every step.
TablePaid == Paid(store)
\* The store holds what the table's slots and payloads hold.
TableTracked == Tracks(store, Held)
\* held() <= most_held(), whatever the charge.
HeldBound == Held <= MostHeld
\* The entries fit the capacity, and the capacity the advertised maximum.
WireBound == WireSize(entries) <= capacity /\ capacity <= MaxCapacity
=============================================================================
