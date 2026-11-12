------------------------------- MODULE Memory -------------------------------
(***************************************************************************)
(* What one S7comm connection holds for its peer, and that each part of   *)
(* it is paid for before it is allocated (verification/README.md,         *)
(* "Resource properties").                                                *)
(*                                                                         *)
(* Four holders, each a store of Resources.tla, threaded in the code's    *)
(* order through src/stdlib/protocols/s7comm.rs:                          *)
(*   - msg: the message Transport::packet puts back together. The first   *)
(*     segment takes `ChargedBytes::with_capacity` of the whole room (the *)
(*     limit, or a last segment's own length); later segments are copied  *)
(*     in with `extend_within`, which never grows. The whole message goes *)
(*     up and is dropped once the server has handled it.                  *)
(*   - dl: the block of a download. Server::request_download charges the  *)
(*     declared length before the download starts; Server::acknowledged   *)
(*     copies each part in with `extend_within`; Server::end_download     *)
(*     hands it to the world and lets it go.                              *)
(*   - list: the rest of a fragmented answer. Server::listing charges the *)
(*     whole list before it encodes it; Server::next_part sends parts and *)
(*     drops it after the last.                                           *)
(*   - queue: each answer, charged by Server::encode before it is         *)
(*     written, then taken by the transport (Server::take_command) and    *)
(*     dropped once written.                                              *)
(* A charge the budget refuses changes nothing: the server answers out of *)
(* memory, or waits, and the model takes no step.                          *)
(*                                                                         *)
(* Sizes are bytes scaled down: one unit stands for a part of a PDU.     *)
(***************************************************************************)
EXTENDS Naturals, Resources

CONSTANTS
    Limit,        \* the connection's budget
    Room,         \* the message limit: the PDU length
    Segments,     \* the segment lengths a client may send
    Loads,        \* the lengths a download may declare
    Lists,        \* the lengths of a list longer than a PDU
    \* Each holder charges before it allocates, as the code does when TRUE.
    MessageFirst, DownloadFirst, ListFirst, AnswerFirst

VARIABLES msg, msgLen, dl, dlLen, dlGot, list, listLen, queue, queued

vars == <<msg, msgLen, dl, dlLen, dlGot, list, listLen, queue, queued>>

Reserved == msg.reserved + dl.reserved + list.reserved + queue.reserved

\* What the code charges and then allocates, in its order, or the order
\* a control puts them in: allocate first, charge after.
Take(first, s, n) == IF first THEN Grow(Reserve(s, n), n) ELSE Reserve(Grow(s, n), n)
\* What the code drops and the charge it gives back.
Drop(s, n) == Release(Shrink(s, n), n)

Fits(n) == Reserved + n <= Limit

Init ==
    /\ msg = Store(0) /\ msgLen = 0
    /\ dl = Store(0) /\ dlLen = 0 /\ dlGot = 0
    /\ list = Store(0) /\ listLen = 0
    /\ queue = Store(0) /\ queued = 0

Others(changed) ==
    /\ "msg" \notin changed => UNCHANGED <<msg, msgLen>>
    /\ "dl" \notin changed => UNCHANGED <<dl, dlLen, dlGot>>
    /\ "list" \notin changed => UNCHANGED <<list, listLen>>
    /\ "queue" \notin changed => UNCHANGED <<queue, queued>>

\* The first segment of a message: room for the whole message, or for a
\* last segment alone.
FirstSegment(n, last) ==
    LET room == IF last THEN n ELSE Room IN
    /\ msgLen = 0 /\ n <= Room /\ Fits(room)
    /\ msg' = Take(MessageFirst, Begin(msg), room)
    /\ msgLen' = room
    /\ Others({"msg"})

\* The server handles the whole message: it answers with one PDU, charged
\* first, and the message is dropped.
Handle(answer) ==
    /\ msgLen > 0 /\ Fits(answer)
    /\ queue' = Take(AnswerFirst, Begin(queue), answer)
    /\ queued' = queued + answer
    /\ msg' = Drop(Begin(msg), msgLen)
    /\ msgLen' = 0
    /\ Others({"msg", "queue"})

\* The transport takes the oldest answer and drops it once written.
Written(n) ==
    /\ n <= queued
    /\ queue' = Drop(Begin(queue), n)
    /\ queued' = queued - n
    /\ Others({"queue"})

\* A request download: the declared length is charged before the download
\* starts, or refused with nothing held.
RequestDownload(n) ==
    /\ dlLen = 0 /\ Fits(n)
    /\ dl' = Take(DownloadFirst, Begin(dl), n)
    /\ dlLen' = n /\ dlGot' = 0
    /\ Others({"dl"})

\* A part comes in and is copied into the room already held: no step of
\* it allocates.
Part(n) ==
    /\ dlLen > 0 /\ dlGot + n <= dlLen
    /\ dl' = Begin(dl)
    /\ dlGot' = dlGot + n
    /\ UNCHANGED dlLen
    /\ Others({"dl"})

\* The download ends, whole or not: the block is let go.
EndDownload ==
    /\ dlLen > 0
    /\ dl' = Drop(Begin(dl), dl.held)
    /\ dlLen' = 0 /\ dlGot' = 0
    /\ Others({"dl"})

\* A list longer than a PDU is charged whole and kept for its follow-ups.
Listing(n) ==
    /\ listLen = 0 /\ Fits(n)
    /\ list' = Take(ListFirst, Begin(list), n)
    /\ listLen' = n
    /\ Others({"list"})

\* The last follow-up lets it go; a later list replaces it the same way.
ListDone ==
    /\ listLen > 0
    /\ list' = Drop(Begin(list), listLen)
    /\ listLen' = 0
    /\ Others({"list"})

Next ==
    \/ \E n \in Segments, last \in BOOLEAN : FirstSegment(n, last)
    \/ \E a \in 1..2 : Handle(a)
    \/ \E n \in 1..queued : Written(n)
    \/ \E n \in Loads : RequestDownload(n)
    \/ \E n \in Segments : Part(n)
    \/ EndDownload
    \/ \E n \in Lists : Listing(n)
    \/ ListDone

Spec == Init /\ [][Next]_vars

MessagePaid == Paid(msg)
DownloadPaid == Paid(dl)
ListPaid == Paid(list)
QueuePaid == Paid(queue)
Charged == WithinLimit([reserved |-> Reserved], Limit)
StoresTrack ==
    /\ Tracks(msg, msgLen)
    /\ Tracks(dl, dlLen)
    /\ Tracks(list, listLen)
    /\ Tracks(queue, queued)
=============================================================================
