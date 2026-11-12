------------------------------ MODULE Keep ------------------------------
\* What a handshake keeps of a received message, in the code's order. One
\* unit is a byte of the message. Before a message of L units is taken,
\* the connection charges room for parsing it (2L), for the chain copied
\* out of it (L) and for the transcript's growth (L, admitted by the
\* state). Taking it parses, copies the chain, grows the transcript into
\* a replacement while the old allocation is live, frees the old one and
\* the parse, then gives back what the room did not keep. The chain is
\* shared by the state, the connection and a ticket; its payment returns
\* when the last of them frees it. A step's output is encoded into storage
\* charged with the output room, freed after the records are made, and
\* only then given back.
EXTENDS Naturals, Resources
CONSTANTS RoomFirst, FreeFirst, LastOwner, EncodingRoom, MaxLen
VARIABLES store, transcript, chain, owners, taken, lost, limit
vars == <<store, transcript, chain, owners, taken, lost, limit>>

Init ==
    /\ store = Store(0) /\ transcript = 0 /\ chain = 0 /\ owners = 0
    /\ taken = 0 /\ lost = FALSE
    /\ limit \in 0..12

\* A message of L units: refused whole, or taken and handled.
Receive(L) ==
    /\ taken < 2 /\ owners = 0 /\ chain = 0
    /\ LET room == 2 * L + L + (transcript + L)
           fits == store.reserved + room <= limit
           s0 == Begin(store)
           \* Admitted first: the room is charged before anything moves.
           s1 == IF RoomFirst THEN Reserve(s0, room) ELSE s0
           s2 == Grow(Grow(s1, 2 * L), L)                  \* parse, chain copy
           s3 == Grow(s2, transcript + L)                  \* replacement transcript
           s4 == IF FreeFirst
                 THEN Release(Shrink(Shrink(s3, transcript), 2 * L), transcript + 2 * L)
                 ELSE Shrink(Shrink(Release(s3, transcript + 2 * L), transcript), 2 * L)
           s5 == IF RoomFirst THEN s4 ELSE Reserve(s4, room - transcript - 2 * L)
       IN IF fits
          THEN /\ store' = s5
               /\ transcript' = transcript + L
               /\ chain' = L /\ owners' = 3
               /\ taken' = taken + 1
               /\ UNCHANGED <<lost, limit>>
          ELSE /\ store' = s0
               \* Taking a message the room was refused for loses it.
               /\ lost' = ~RoomFirst
               /\ UNCHANGED <<transcript, chain, owners, taken, limit>>

\* The state, then the connection, then the ticket drops its share.
Drop ==
    /\ owners > 0
    /\ owners' = owners - 1
    /\ LET s0 == Begin(store)
       IN store' = IF owners = 1
                   THEN Release(Shrink(s0, chain), chain)
                   \* Without the last-owner rule, the connection's close
                   \* gives the chain's charge back while the ticket holds it.
                   ELSE IF ~LastOwner /\ owners = 2
                        THEN Release(s0, chain)
                        ELSE s0
    /\ chain' = IF owners = 1 THEN 0 ELSE chain
    /\ UNCHANGED <<transcript, taken, lost, limit>>

\* A step's output: one unit of encoding and its record.
Send ==
    /\ LET out == IF EncodingRoom THEN 2 ELSE 1
           fits == store.reserved + out <= limit
           s0 == Begin(store)
           s1 == Grow(Grow(Reserve(s0, out), 1), 1)        \* encoding, record
           s2 == Release(Shrink(Shrink(s1, 1), 1), out)    \* sent and freed
       IN /\ fits
          /\ store' = s2
    /\ UNCHANGED <<transcript, chain, owners, taken, lost, limit>>

Next == (\E L \in 1..MaxLen : Receive(L)) \/ Drop \/ Send
Spec == Init /\ [][Next]_vars
TypeOK == /\ transcript \in Nat /\ chain \in Nat /\ owners \in 0..3
          /\ taken \in 0..2 /\ lost \in BOOLEAN
KeepPaid == Paid(store)
KeepWithinLimit == WithinLimit(store, limit)
KeepTracks == Tracks(store, transcript + chain)
RefusalKeepsMessage == ~lost
=============================================================================
