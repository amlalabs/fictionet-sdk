------------------------- MODULE VersionResources -------------------------
(***************************************************************************)
(* The storage of QUIC version negotiation (RFC 9368, RFC 9369), threaded  *)
(* through Resources.tla. A connection is charged once, when it opens, for *)
(* every Initial key set it may hold: its own and another version's, one   *)
(* of them while it is derived. No change of version charges again, so     *)
(* none waits for budget. A client's copy of a Retry is charged on its     *)
(* own, and a refusal discards that Retry.                                 *)
(*                                                                         *)
(* One client connection and one server connection, each with a store.   *)
(* Units: K is one set of Initial keys as held, T what a derivation holds  *)
(* beside them (none in rustls, whose HKDF expanders are inline values),  *)
(* P the copy of a Retry. The room charged                                *)
(* at opening is 2 * (K + T) (Keys::INITIAL_ROOM in crypto.rs, with K     *)
(* the boxed keys' sizes, Keys::HEAP). Others is what the rest of the      *)
(* connection holds of the same budget; it changes between steps, so a     *)
(* charge can be refused at any point.                                     *)
(*                                                                         *)
(* The steps and the code they follow (quinn-proto/src):                   *)
(*   ClientOpen       endpoint.rs Endpoint::connect                        *)
(*   ClientTry        connection/mod.rs prepare_other_initial              *)
(*   ClientAdopt      connection/mod.rs adopt_tried_version                *)
(*   ClientDropTried  negotiation's other keys dropped in read_crypto      *)
(*   ClientSettle     connection/mod.rs read_crypto                        *)
(*   ClientRestart    connection/mod.rs restart_in_version                 *)
(*   ClientRetry      the Retry arm of process_decrypted_packet,           *)
(*                    packet/retry.rs PseudoPacket                         *)
(*   ClientDone       connection/mod.rs drop_initial_keys                  *)
(*   ServerAccept     endpoint.rs Endpoint::accept, and the server's       *)
(*                    switch to the negotiated version                     *)
(*   ServerDrop       the Handshake arm of process_decrypted_packet        *)
(*   ServerDone       connection/mod.rs drop_initial_keys                  *)
(* A Retry may follow a restart: each attempt takes one (RFC 9000 section  *)
(* 17.2.5.2). A server's Retry and Version Negotiation packet are written *)
(* in its send buffer and allocate nothing (Kani: retry_storage,           *)
(* token_storage and version_negotiation_storage); they are not steps.     *)
(*                                                                         *)
(* Flags, TRUE in the code, each turned off by one control:                *)
(*   ChargeAtOpen     a connection is charged its keys' room as it opens   *)
(*   CoverDerivation  the room covers a derivation's expanders             *)
(*   CoverTwoSets     the room covers two key sets, not one                *)
(*   DropTriedFirst   a restart or a Retry frees tried keys before         *)
(*                    deriving new ones                                    *)
(*   FreeFirst        keys are freed before their charge is released       *)
(*   ChargeRetryCopy  the copy of a Retry is charged before it is made     *)
(*   HonorRefusal     a refused charge stops the step                      *)
(***************************************************************************)
EXTENDS Naturals, Resources

CONSTANTS K, T, P, Limit,
          ChargeAtOpen, CoverDerivation, CoverTwoSets, DropTriedFirst,
          FreeFirst, ChargeRetryCopy, HonorRefusal

Set == IF CoverDerivation THEN K + T ELSE K
Room == IF ~ChargeAtOpen THEN 0 ELSE IF CoverTwoSets THEN 2 * Set ELSE Set

VARIABLES
    cstore, cothers,   \* client key store, and the rest of its budget's use
    pstore,            \* the client's Retry copy
    copen,             \* "idle", "open", "done" or "refused"
    cother,            \* the client holds an offered version's keys
    csettled,          \* the client knows the negotiated version
    creacted,          \* the client started again after Version Negotiation
    cretry,            \* the client followed a Retry in this attempt
    sstore, sothers,
    sopen,             \* "idle", "open", "done" or "refused"
    sretained,         \* the server holds the original version's keys
    refused,           \* a charge was refused
    retriedAfterRestart

vars == <<cstore, cothers, pstore, copen, cother, csettled, creacted, cretry,
          sstore, sothers, sopen, sretained, refused, retriedAfterRestart>>
client == <<cstore, pstore, copen, cother, csettled, creacted, cretry>>
server == <<sstore, sopen, sretained>>

\* Whether a charge of n is granted, beside the other users.
Fits(s, others, n) == ~HonorRefusal \/ n <= Limit - others - s.reserved

\* A derivation of one key set: its keys and expanders, then the expanders go.
Derive(s) == Shrink(Grow(s, K + T), T)

\* Freeing the last key set and giving back the room, in either order.
Close(s) == IF FreeFirst THEN Release(Shrink(s, K), Room)
                         ELSE Shrink(Release(s, Room), K)

Init ==
    /\ cstore = Store(0) /\ pstore = Store(0)
    /\ cothers \in 0..Limit
    /\ copen = "idle"
    /\ cother = FALSE /\ csettled = FALSE /\ creacted = FALSE /\ cretry = FALSE
    /\ sstore = Store(0)
    /\ sothers \in 0..Limit
    /\ sopen = "idle" /\ sretained = FALSE
    /\ refused = FALSE /\ retriedAfterRestart = FALSE

Client(step) == step /\ UNCHANGED server /\ UNCHANGED sothers
Server(step) == step /\ UNCHANGED client /\ UNCHANGED <<cothers, retriedAfterRestart>>

(* Endpoint::connect: the room first, then the first flight's keys. A
   refusal opens nothing. *)
ClientOpen == Client(
    /\ copen = "idle"
    /\ LET s == Begin(cstore)
       IN IF Fits(s, cothers, Room)
          THEN /\ cstore' = Derive(Reserve(s, Room))
               /\ copen' = "open"
               /\ UNCHANGED refused
          ELSE /\ cstore' = s
               /\ copen' = "refused"
               /\ refused' = TRUE
    /\ UNCHANGED <<pstore, cother, csettled, creacted, cretry, cothers,
                   retriedAfterRestart>>)

ClientUnsettled == copen = "open" /\ ~csettled

(* A server Initial in an offered version: the client derives that
   version's keys to try them. *)
ClientTry == Client(
    /\ ClientUnsettled /\ ~cother
    /\ cstore' = Derive(Begin(cstore))
    /\ cother' = TRUE
    /\ UNCHANGED <<pstore, copen, csettled, creacted, cretry, cothers, refused,
                   retriedAfterRestart>>)

(* The tried packet authenticates: the tried keys replace the current ones. *)
ClientAdopt == Client(
    /\ ClientUnsettled /\ cother
    /\ cstore' = Shrink(Begin(cstore), K)
    /\ cother' = FALSE /\ csettled' = TRUE
    /\ UNCHANGED <<pstore, copen, creacted, cretry, cothers, refused,
                   retriedAfterRestart>>)

(* CRYPTO data in the current version: the tried keys go. *)
ClientDropTried == Client(
    /\ ClientUnsettled /\ cother
    /\ cstore' = Shrink(Begin(cstore), K)
    /\ cother' = FALSE /\ csettled' = TRUE
    /\ UNCHANGED <<pstore, copen, creacted, cretry, cothers, refused,
                   retriedAfterRestart>>)

ClientSettle == Client(
    /\ ClientUnsettled /\ ~cother
    /\ cstore' = Begin(cstore)
    /\ csettled' = TRUE
    /\ UNCHANGED <<pstore, copen, cother, creacted, cretry, cothers, refused,
                   retriedAfterRestart>>)

(* New Initial keys beside the current ones, which are then freed: tried
   keys go first, or, in the control, after. *)
Renew(s) ==
    LET first == IF cother /\ DropTriedFirst THEN Shrink(s, K) ELSE s
        derived == Derive(first)
        after == IF cother /\ ~DropTriedFirst THEN Shrink(derived, K) ELSE derived
    IN Shrink(after, K)

(* Version Negotiation, once: a new attempt, which may take a Retry. *)
ClientRestart == Client(
    /\ ClientUnsettled /\ ~creacted
    /\ cstore' = Renew(Begin(cstore))
    /\ cother' = FALSE /\ creacted' = TRUE /\ cretry' = FALSE
    /\ UNCHANGED <<pstore, copen, csettled, cothers, refused,
                   retriedAfterRestart>>)

(* A Retry, once per attempt: its copy is charged, checked and freed, then
   the keys for the new connection ID replace the current ones. A refused
   copy discards the Retry. *)
ClientRetry == Client(
    /\ ClientUnsettled /\ ~cretry
    /\ LET p == Begin(pstore)
       IN IF ~ChargeRetryCopy
          THEN /\ pstore' = Shrink(Grow(p, P), P)
               /\ cstore' = Renew(Begin(cstore))
               /\ cother' = FALSE /\ cretry' = TRUE
               /\ retriedAfterRestart' = (retriedAfterRestart \/ creacted)
               /\ UNCHANGED refused
          ELSE IF Fits(Begin(cstore), cothers, P)
          THEN /\ pstore' = Release(Shrink(Grow(Reserve(p, P), P), P), P)
               /\ cstore' = Renew(Begin(cstore))
               /\ cother' = FALSE /\ cretry' = TRUE
               /\ retriedAfterRestart' = (retriedAfterRestart \/ creacted)
               /\ UNCHANGED refused
          ELSE /\ pstore' = p /\ cstore' = Begin(cstore)
               /\ refused' = TRUE
               /\ UNCHANGED <<cother, cretry, retriedAfterRestart>>
    /\ UNCHANGED <<copen, csettled, creacted, cothers>>)

(* The client sends its first Handshake packet: the Initial keys and their
   room go. *)
ClientDone == Client(
    /\ copen = "open" /\ csettled /\ ~cother
    /\ cstore' = Close(Begin(cstore))
    /\ copen' = "done"
    /\ UNCHANGED <<pstore, cother, csettled, creacted, cretry, cothers, refused,
                   retriedAfterRestart>>)

(* Endpoint::accept: the room first, then the connection's keys, and the
   negotiated version's beside them when it upgrades. *)
ServerAccept == Server(
    /\ sopen = "idle"
    /\ \E upgrade \in BOOLEAN:
        LET s == Begin(sstore)
        IN IF Fits(s, sothers, Room)
           THEN LET opened == Derive(Reserve(s, Room))
                IN /\ sstore' = IF upgrade THEN Derive(opened) ELSE opened
                   /\ sretained' = upgrade
                   /\ sopen' = "open"
                   /\ UNCHANGED refused
           ELSE /\ sstore' = s
                /\ sopen' = "refused"
                /\ refused' = TRUE
                /\ UNCHANGED sretained
    /\ UNCHANGED sothers)

(* A Handshake packet in the negotiated version: the retained keys go. *)
ServerDrop == Server(
    /\ sopen = "open" /\ sretained
    /\ sstore' = Shrink(Begin(sstore), K)
    /\ sretained' = FALSE
    /\ UNCHANGED <<sopen, sothers, refused>>)

ServerDone == Server(
    /\ sopen = "open" /\ ~sretained
    /\ sstore' = Close(Begin(sstore))
    /\ sopen' = "done"
    /\ UNCHANGED <<sretained, sothers, refused>>)

(* The rest of each connection takes or frees budget between steps. *)
ClientOthers ==
    /\ cothers' \in 0..(Limit - cstore.reserved - pstore.reserved)
    /\ UNCHANGED <<client, server, sothers, refused, retriedAfterRestart>>
ServerOthers ==
    /\ sothers' \in 0..(Limit - sstore.reserved)
    /\ UNCHANGED <<client, server, cothers, refused, retriedAfterRestart>>

Next == ClientOpen \/ ClientTry \/ ClientAdopt \/ ClientDropTried
        \/ ClientSettle \/ ClientRestart \/ ClientRetry \/ ClientDone
        \/ ServerAccept \/ ServerDrop \/ ServerDone
        \/ ClientOthers \/ ServerOthers

Spec == Init /\ [][Next]_vars

\* No moment of a step holds more than is reserved, on either side.
AllPaid == Paid(cstore) /\ Paid(pstore) /\ Paid(sstore)
\* The charges, beside the budget's other users, stay within its limit.
WithinLimits == /\ WithinLimit(cstore, Limit - cothers - pstore.reserved)
                /\ WithinLimit(sstore, Limit - sothers)
\* Each store holds the key sets the state says.
ClientTracks == Tracks(cstore, (IF copen = "open" THEN K ELSE 0)
                               + (IF cother THEN K ELSE 0))
                /\ Tracks(pstore, 0)
ServerTracks == Tracks(sstore, (IF sopen = "open" THEN K ELSE 0)
                               + (IF sretained THEN K ELSE 0))

\* Reachability: each must be violated, so the model is not vacuous.
NeverRefused == ~refused
NeverUpgraded == ~sretained
NeverRetriedAfterRestart == ~retriedAfterRestart
=============================================================================
