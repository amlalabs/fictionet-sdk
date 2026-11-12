------------------------------ MODULE Tickets ------------------------------
\* What resumption keeps, in the code's order. One unit is a byte.
\*
\* A client's connection holds the server's chain, Chain units, paid from
\* its budget (Keep.tla). Its session store keeps tickets: each the
\* ticket's bytes, Ticket units, and a copy of the chain, charged to the
\* store's own budget before they are made. An evicted ticket is freed
\* before its payment returns. The connection closes whatever the store
\* keeps.
\*
\* A server makes a ticket in one room, charged before anything is made:
\* the nonce, the session's encoding and the sealed ticket, all live at
\* once. The encoding is freed once sealed. The message carrying the
\* ticket is admitted to the flight before it is encoded, and the ticket
\* and its nonce stay paid until the message is sent. Opening a ticket
\* charges the most its plaintext takes, as the ticketer or store declares
\* it, before it is made. A resumed session's chain is copied, charged
\* first.
EXTENDS Naturals, Resources
CONSTANTS Copy, PayFirst, FreeFirst, RoomFirst, Admit, PaidUntilSent
CONSTANTS Chain, Ticket, MaxTickets

Nonce == 1
Plain == 2
Sealed == 3
Message == 4
Most == 2

VARIABLES conn, cache, server, tickets, shared, closed, made, opened
vars == <<conn, cache, server, tickets, shared, closed, made, opened>>

\* What one ticket in the store holds.
Kept == IF Copy THEN Chain + Ticket ELSE Ticket

Init ==
    /\ conn = [Store(Chain) EXCEPT !.held = Chain, !.peak = Chain]
    /\ cache = Store(0) /\ server = Store(0)
    /\ tickets = 0 /\ shared = 0 /\ closed = FALSE
    /\ made = 0 /\ opened = FALSE

\* The store keeps a ticket the open connection received.
Keep ==
    /\ ~closed /\ tickets < MaxTickets
    /\ LET c0 == Begin(cache)
       IN cache' = IF PayFirst THEN Grow(Reserve(c0, Kept), Kept)
                   ELSE Reserve(Grow(c0, Kept), Kept)
    /\ tickets' = tickets + 1
    \* Without the copy, the ticket shares the connection's chain.
    /\ shared' = IF Copy THEN shared ELSE shared + 1
    /\ conn' = Begin(conn)
    /\ UNCHANGED <<server, closed, made, opened>>

\* The connection closes; its chain goes unless a ticket shares it.
Close ==
    /\ ~closed
    /\ closed' = TRUE
    /\ conn' = IF shared = 0 THEN Release(Shrink(Begin(conn), Chain), Chain)
               ELSE Begin(conn)
    /\ UNCHANGED <<cache, server, tickets, shared, made, opened>>

\* The store evicts a ticket.
Evict ==
    /\ tickets > 0
    /\ LET c0 == Begin(cache)
       IN cache' = IF FreeFirst THEN Release(Shrink(c0, Kept), Kept)
                   ELSE Shrink(Release(c0, Kept), Kept)
    /\ tickets' = tickets - 1
    /\ shared' = IF shared > 0 THEN shared - 1 ELSE 0
    \* The last ticket sharing a closed connection's chain frees it.
    /\ conn' = IF shared = 1 /\ closed THEN Release(Shrink(Begin(conn), Chain), Chain)
               ELSE Begin(conn)
    /\ UNCHANGED <<server, closed, made, opened>>

\* A server makes a ticket and sends it.
Make ==
    /\ made < 2
    /\ LET room == Nonce + Plain + Sealed
           s0 == Begin(server)
           s1 == IF RoomFirst THEN Reserve(s0, room) ELSE s0
           s2 == Grow(Grow(Grow(s1, Nonce), Plain), Sealed)
           s3 == IF RoomFirst THEN s2 ELSE Reserve(s2, room)
           s4 == Release(Shrink(s3, Plain), Plain)                 \* encoding freed once sealed
           s5 == IF Admit THEN Grow(Reserve(s4, Message), Message)  \* the message in the flight
                 ELSE Reserve(Grow(s4, Message), Message)
           s6 == IF PaidUntilSent
                 THEN Release(Shrink(Shrink(s5, Message), Nonce + Sealed),
                              Message + Nonce + Sealed)
                 ELSE Release(Shrink(Shrink(Release(s5, Nonce + Sealed), Message),
                                     Nonce + Sealed), Message)
       IN server' = s6
    /\ made' = made + 1
    /\ UNCHANGED <<conn, cache, tickets, shared, closed, opened>>

\* A server opens a ticket whose plaintext takes `plain`, at most what
\* was declared, and resumes.
Open(plain) ==
    /\ ~opened
    /\ LET s0 == Begin(server)
           s1 == Grow(Reserve(s0, Most), plain)
           s2 == Grow(Reserve(s1, Chain), Chain)                    \* the resumed chain
       IN server' = Release(Shrink(s2, plain), Most)                \* plaintext freed
    /\ opened' = TRUE
    /\ UNCHANGED <<conn, cache, tickets, shared, closed, made>>

Next == Keep \/ Close \/ Evict \/ Make \/ (\E plain \in 1..Most : Open(plain))
Spec == Init /\ [][Next]_vars

TypeOK == /\ tickets \in 0..MaxTickets /\ shared \in 0..MaxTickets
          /\ closed \in BOOLEAN /\ made \in 0..2 /\ opened \in BOOLEAN
ConnPaid == Paid(conn)
CachePaid == Paid(cache)
ServerPaid == Paid(server)
\* A closed connection's budget is back to nothing, whatever the store keeps.
ClosedHoldsNothing == closed => conn.reserved = 0
ConnTracks == Tracks(conn, IF closed /\ shared = 0 THEN 0 ELSE Chain)
CacheTracks == Tracks(cache, tickets * Kept)
ServerTracks == Tracks(server, IF opened THEN Chain ELSE 0)
=============================================================================
