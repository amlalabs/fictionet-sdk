---------------------------- MODULE Assembly ----------------------------
(***************************************************************************)
(* A unit kept from pieces in charged storage; one model unit stands for *)
(* some bytes. Deliver is each of the three ways a unit is kept:         *)
(*   - src/stdlib/protocols/http1.rs, RequestStream::push: HTTP/1 head   *)
(*     assembly, doubling what it holds (DoubleCapacity = FALSE), in new *)
(*     blocks from the pools or Chunk::block, each charged whole while   *)
(*     the old one is held (ChargeWhole), no floor, waiting for memory  *)
(*     when refused;                                                       *)
(*   - src/stdlib/protocols/http2.rs, HeaderBlocks::join: HTTP/2 header  *)
(*     blocks in ChargedSegments (src/stdlib/layer/charged.rs, append),  *)
(*     keeping a first segment of Floor, with its place, between blocks, *)
(*     waiting when refused (Segmented);                                  *)
(*   - src/stdlib/web/httpd/http2/respond.rs, Respond::collect: the     *)
(*     request body, in ChargedSegments (body_storage), no floor; a      *)
(*     refusal ends the request (FailWhenRefused). A body whose          *)
(*     content-length is known takes, with its first piece, one segment  *)
(*     of that length or of the exchange's window if that is less       *)
(*     (Known, Window, ChargedSegments::first), and grows by segments   *)
(*     past it. One in more than one segment is copied                  *)
(*     once into a block of its length, charged first, when it is handed *)
(*     on (JoinWhole, Body::from_segments).                               *)
(* Segmented storage never moves its bytes: a piece fills the room in    *)
(* the last segment, and the rest goes in one new segment, charged before *)
(* it is allocated, of the rest or a share of what is held (held \div    *)
(* Share, at least LeastSegment) if that is more, never past the unit's  *)
(* length; when the budget has no room for that, as much of it as fits,  *)
(* down to the rest or LeastSegment. Each segment has a place, of Place, *)
(* in a list of places that grows when full to twice its places, at least*)
(* FirstPlaces, or to as many as fit, and that moves when it grows: the  *)
(* old places stay live and charged beside the new until they are moved *)
(* (ChargedVec::reserve). The segment's start and its place are charged  *)
(* before the rest of the segment (PlaceFirst); before, the segment took *)
(* all it wanted first and its place could find no room.                 *)
(* Moving storage (Segmented = FALSE) is the HTTP/2 storage before:      *)
(* ChargedBytes, doubling the capacity (DoubleCapacity), each move       *)
(* charged whole beside the old allocation (ChargeWhole), and the        *)
(* largest block that fits when doubling does not (LargestWhenRefused). *)
(* Before 84530d0d5 a move charged only the growth (ChargeWhole = FALSE).*)
(* A head or header block the budget refuses waits: the refusal changes  *)
(* nothing but the record of whether it had room after all.            *)
(* Finish is decode and clear, or handing a head or body on.            *)
(* OtherParts is the rest of the shared budget: another of the client's *)
(* connections, taking and freeing room between units, and within one   *)
(* too when BudgetMovesInUnit.                                            *)
(*                                                                         *)
(* Pool rounding and spare capacity in the first delivered chunk are     *)
(* abstracted away: a first block has the delivery's size. A unit is at  *)
(* most UnitLimit, or exactly its known length, in pieces of the sizes  *)
(* in PieceSizes, and one of unknown length may end after any piece.    *)
(***************************************************************************)
EXTENDS Naturals, Resources

CONSTANTS UnitLimit,          \* the unit's limit: the head, block or body limit
          PieceSizes,         \* the sizes a delivery or fragment piece takes
          BudgetLimit,        \* the budget the unit shares with OtherParts
          Floor,              \* storage kept between units (HeaderBlocks::keep)
          FailWhenRefused,    \* a refusal ends the unit (Respond) instead of waiting
          DoubleCapacity,     \* doubling the capacity (HTTP/2) or what is held (HTTP/1)
          BudgetMovesInUnit,  \* the rest of the budget changes while a unit is joined
          Double,             \* full storage is replaced by storage at least twice as large
          LargestWhenRefused, \* refused that, the largest block that fits, not one of exactly the need
          ChargeWhole,        \* a move charges the whole new block beside the old
          ChargeFirst,        \* storage is charged before it is allocated
          Segmented,          \* growth adds a segment and moves nothing
          Known,              \* the unit's length is known from its first piece
          JoinWhole,          \* a unit in more than one segment is copied whole when handed on
          Share,              \* a new segment is at least what is held divided by this
          LeastSegment,       \* the least segment, unless the rest or the limit needs less
          Window,             \* the most a unit of known length reserves with its first piece
          Place,              \* what a segment's place costs
          FirstPlaces,        \* the places an empty or small list of places grows to
          PlaceFirst,         \* a segment's start and place are charged before the rest of it
          HeldShares,         \* HeldBound: Share * peak <= HeldShares * input + Share * HeldFixed
          HeldFixed

FloorSegments == IF Floor > 0 THEN 1 ELSE 0

ASSUME /\ UnitLimit > 0 /\ BudgetLimit >= Floor + FloorSegments * Place
       /\ Floor \in 0..UnitLimit
       /\ PieceSizes # {} /\ PieceSizes \subseteq 1..UnitLimit
       /\ Share > 0 /\ LeastSegment > 0
       /\ Window > 0 /\ Place > 0 /\ FirstPlaces > 0
       /\ Known => /\ Floor = 0 /\ FailWhenRefused
                   /\ \A n \in PieceSizes : n <= Window

Min(a, b) == IF a < b THEN a ELSE b
Max(a, b) == IF a > b THEN a ELSE b

\* Segmented storage moves nothing it holds, so the only copy is the join
\* of a unit handed on whole, once.
\* Doubling the capacity: the capacities moved out of before the last
\* move form a series in which each is at least twice the one before, so
\* they come to less than twice the last of them, and the delivery that
\* made that move brought the unit past it. The cap at UnitLimit only
\* stops the series: a block at the limit never moves again.
\* Doubling what is held (HTTP/1): if h is what a move copies, each h is
\* more than twice the h two moves before, so the copies come to less
\* than twice the last two; the unit is past both, and so less than three
\* times what was received.
\* A block the budget had no room to double is the largest that fits; it
\* moves at most once more, since a move needs room for a larger block
\* beside it, and that move copies less than the unit holds.
CopyPer == IF Segmented THEN 1 ELSE IF DoubleCapacity THEN 2 ELSE 3

\* The first block copies nothing that was held, and nor does a move out
\* of an empty floor: there is no fixed copying to add.
CopyFixed == 0

VARIABLES held,     \* the unit's bytes kept so far
          capacity, \* the storage that holds them: the block, or the segments
          segments, \* how many segments the storage is in
          places,   \* the places the list of segments has
          length,   \* the unit's length: known, or its limit
          free,     \* the budget's room
          others,   \* what the rest of the budget holds
          store,    \* the bytes' storage (Resources.tla)
          slots,    \* the places' storage
          received, \* the unit's bytes delivered
          copied,   \* bytes copied into fresh storage by moves and joins
          phase,    \* joining, done, or failed
          refusedRoom \* a growth was refused although its start and place fit
vars == <<held, capacity, segments, places, length, free, others, store, slots,
          received, copied, phase, refusedRoom>>

\* The unit's size, which what it holds is bounded by: what has arrived.
Input == received

Init ==
    /\ held = 0 /\ capacity = Floor
    /\ segments = FloorSegments /\ places = FloorSegments
    /\ length \in IF Known THEN 1..UnitLimit ELSE {UnitLimit}
    /\ others \in 0..(BudgetLimit - Floor - FloorSegments * Place)
    /\ free = BudgetLimit - Floor - FloorSegments * Place - others
    /\ store = Grow(Reserve(Store(0), Floor), Floor)
    /\ slots = Grow(Reserve(Store(0), FloorSegments * Place), FloorSegments * Place)
    /\ received = 0 /\ copied = 0 /\ phase = "joining" /\ refusedRoom = FALSE

\* What a move to `target` charges: the whole new block, or, as
\* ChargedBytes did before 84530d0d5, only its growth.
Extra(target) == IF ChargeWhole THEN target ELSE target - capacity

\* The largest block the budget has room for.
LargestFit == IF ChargeWhole THEN free ELSE capacity + free

\* The block a full one is replaced by, for `need` bytes.
Target(need) ==
    LET want == IF Double
                THEN Min(UnitLimit, Max(need, 2 *
                         (IF DoubleCapacity THEN capacity ELSE held)))
                ELSE need
    IN IF Extra(want) <= free THEN want
       ELSE IF LargestWhenRefused THEN LargestFit
       ELSE need

\* A move to `target`, threaded through the store in the code's order:
\* charge, allocate, (copy,) free the old block, give its charge back.
\* Without ChargeWhole the old block's charge became part of the new one,
\* and nothing is given back.
Move(target) ==
    LET start == Begin(store)
        made == IF ChargeFirst THEN Grow(Reserve(start, Extra(target)), target)
                ELSE Reserve(Grow(start, target), Extra(target))
        dropped == Shrink(made, capacity)
    IN Release(dropped, IF ChargeWhole THEN capacity ELSE 0)

\* The segment a piece whose `rest` does not fit in the room left wants,
\* and the least it takes (ChargedSegments::append), or, for the first
\* piece of a unit of known length, exactly that length or the window if
\* it is less (body_storage, ChargedSegments::first).
Want(rest) ==
    IF Known /\ capacity = 0 THEN Min(length, Window)
    ELSE Min(Max(rest, Max(held \div Share, LeastSegment)), length - capacity)
Least(rest) ==
    IF Known /\ capacity = 0 THEN Min(length, Window)
    ELSE Max(rest, Min(Want(rest), LeastSegment))

\* The list of places is full: one more segment needs it to grow.
Full == segments = places

\* How many places a full list grows by with `room` free: up to twice its
\* places, at least FirstPlaces, as many as fit beside the old places,
\* which stay live while they move (ChargedVec::reserve).
Added(room) ==
    IF room >= places * Place
    THEN Min((room - places * Place) \div Place, Max(2 * places, FirstPlaces) - places)
    ELSE 0

\* The places growing by k, threaded through their store in the code's
\* order: the new places and the old ones charged, the new allocated, the
\* old freed and their charge for the move given back.
PlacesGrown(k) ==
    LET moving == places * Place
    IN Release(Shrink(Grow(Reserve(Begin(slots), k * Place + moving),
                           (places + k) * Place), moving), moving)

\* Whether a segment for `rest` and its place fit the room the budget has:
\* its start, and, for a full list, one more place beside the old ones.
Fits(rest) == Least(rest) + (IF Full THEN (1 + places) * Place ELSE 0) <= free

\* A failed unit: its storage, its places and their charge go.
Fail ==
    /\ store' = Release(Shrink(Begin(store), capacity), capacity)
    /\ slots' = Release(Shrink(Begin(slots), places * Place), places * Place)
    /\ free' = free + capacity + places * Place
    /\ capacity' = 0 /\ held' = 0 /\ segments' = 0 /\ places' = 0
    /\ phase' = "failed"
    /\ UNCHANGED <<copied, received, length>>

\* A growth for `rest` the budget refused: recorded if it fitted after
\* all. A body ends; a head or block waits, and nothing else changes.
Refused(rest) ==
    /\ refusedRoom' = (refusedRoom \/ Fits(rest))
    /\ IF FailWhenRefused
       THEN Fail
       ELSE /\ store' = Begin(store) /\ slots' = Begin(slots)
            /\ UNCHANGED <<held, capacity, segments, places, free, copied,
                           received, phase, length>>

\* A piece of n bytes.
Deliver(n) ==
    /\ phase = "joining" /\ received + n <= length
    /\ LET need == held + n
           target == Target(need)
           rest == need - capacity
       IN IF need <= capacity
          THEN \* Kept in place.
               /\ held' = need /\ received' = received + n
               /\ store' = Begin(store) /\ slots' = Begin(slots)
               /\ UNCHANGED <<capacity, segments, places, free, copied, phase,
                              length, refusedRoom>>
          ELSE IF Segmented
          THEN \* One more segment and its place, charged, then allocated;
               \* nothing moves. With PlaceFirst, the segment's start, then
               \* its place, then the rest of it as far as there is room;
               \* before, as much of it as fitted, then its place.
               LET first == IF PlaceFirst THEN Least(rest) ELSE Min(Want(rest), free)
                   k == IF Full THEN Added(free - first) ELSE 0
                   segment == IF PlaceFirst
                              THEN first + Min(Want(rest) - first, free - first - k * Place)
                              ELSE first
               IN IF Least(rest) <= free /\ (~Full \/ k >= 1)
                  THEN /\ store' = Grow(Reserve(Begin(store), segment), segment)
                       /\ slots' = IF Full THEN PlacesGrown(k) ELSE Begin(slots)
                       /\ places' = places + k
                       /\ capacity' = capacity + segment
                       /\ segments' = segments + 1
                       /\ held' = need /\ received' = received + n
                       /\ free' = free - segment - k * Place
                       /\ UNCHANGED <<copied, phase, length, refusedRoom>>
                  ELSE Refused(rest)
          ELSE IF need <= target /\ Extra(target) <= free
          THEN /\ store' = Move(target) /\ slots' = Begin(slots)
               /\ capacity' = target /\ held' = need
               /\ free' = free - Extra(target)
                           + (IF ChargeWhole THEN capacity ELSE 0)
               /\ copied' = copied + held
               /\ received' = received + n
               /\ UNCHANGED <<segments, places, phase, length, refusedRoom>>
          ELSE \* Refused. A head or header block waits: no step. A body ends,
               \* and its storage and charge go.
               /\ FailWhenRefused
               /\ Fail
               /\ UNCHANGED refusedRoom
    /\ UNCHANGED others

\* What a unit leaves when it is done (ChargedSegments::clear): its
\* segments past the floor go with their charge, then its places down to
\* the floor's, when the budget has room to move the ones kept.
Clear ==
    LET room == free + capacity - Floor
        keep == FloorSegments
        moved == places > keep /\ room >= keep * Place
    IN /\ store' = Release(Shrink(Begin(store), capacity - Floor), capacity - Floor)
       /\ slots' = IF moved
                   THEN Release(Release(Shrink(Grow(Reserve(Begin(slots), keep * Place),
                                                    keep * Place), places * Place),
                                        (places - keep) * Place), keep * Place)
                   ELSE Begin(slots)
       /\ places' = IF moved THEN keep ELSE places
       /\ free' = room + (IF moved THEN (places - keep) * Place ELSE 0)
       /\ capacity' = Floor /\ held' = 0 /\ segments' = FloorSegments

\* The unit is whole: what it held past the floor goes. A unit handed on
\* whole from more than one segment is first copied into a block of its
\* length, charged before it is allocated, and its segments and places go
\* as it is; with no room for that it fails.
Finish ==
    /\ phase = "joining" /\ received > 0 /\ (Known => received = length)
    /\ IF JoinWhole /\ segments > 1
       THEN IF held <= free
            THEN LET joined == Grow(Reserve(Begin(store), held), held)
                     freed == Release(Shrink(joined, capacity), capacity)
                 IN /\ store' = Release(Shrink(freed, held), held)
                    /\ slots' = Release(Shrink(Begin(slots), places * Place), places * Place)
                    /\ copied' = copied + held
                    /\ free' = free + capacity + places * Place
                    /\ capacity' = 0 /\ held' = 0 /\ segments' = 0 /\ places' = 0
                    /\ phase' = "done"
                    /\ UNCHANGED <<others, received, length, refusedRoom>>
            ELSE Fail /\ UNCHANGED <<others, refusedRoom>>
       ELSE /\ Clear /\ phase' = "done"
            /\ UNCHANGED <<others, received, copied, length, refusedRoom>>

\* The next unit, of a length of its own when known.
Start ==
    /\ phase \in {"done", "failed"}
    /\ received' = 0 /\ copied' = 0 /\ phase' = "joining"
    /\ length' \in IF Known THEN 1..UnitLimit ELSE {UnitLimit}
    /\ store' = Begin(store) /\ slots' = Begin(slots)
    /\ UNCHANGED <<held, capacity, segments, places, free, others, refusedRoom>>

OtherParts ==
    /\ BudgetMovesInUnit \/ phase # "joining"
    /\ others' \in 0..(BudgetLimit - store.reserved - slots.reserved)
    /\ free' = BudgetLimit - store.reserved - slots.reserved - others'
    /\ store' = Begin(store) /\ slots' = Begin(slots)
    /\ UNCHANGED <<held, capacity, segments, places, length, received, copied,
                   phase, refusedRoom>>

Next == (\E n \in PieceSizes : Deliver(n)) \/ Finish \/ Start \/ OtherParts
Spec == Init /\ [][Next]_vars

\* No moment held more than the assembly had reserved, for its bytes or
\* for their places.
AssemblyPaid == Paid(store) /\ Paid(slots)
\* What it reserved, and the rest of the budget, stay within the limit.
AssemblyWithinLimit ==
    /\ store.reserved + slots.reserved + others <= BudgetLimit
    /\ free + others + store.reserved + slots.reserved = BudgetLimit
\* The stores hold the storage the state says.
AssemblyTracks == Tracks(store, capacity) /\ Tracks(slots, places * Place)
\* The copying is linear in what arrived.
LinearCopy == copied <= CopyPer * received + CopyFixed
\* No growth was refused while its segment's start and its place fitted.
NoRefusalWithRoom == ~refusedRoom
\* No moment held more bytes than HeldShares / Share times what arrived
\* and a fixed term: what the budget must have for the unit. For segmented
\* storage, the unit's bytes, the room in its last segment (a share of
\* them, or the least segment) and the floor; for a known length, the
\* window it reserves with its first piece; for a unit joined when handed
\* on, its bytes once more.
HeldBound == Share * store.peak <= HeldShares * Input + Share * HeldFixed
=============================================================================
