------------------------------ MODULE Spans ------------------------------
\* One unit is one FragmentSpan allocation slot. Reserve two available
\* slots before decrypting a record; insertion uses at most those slots.
\* The old allocation and its replacement overlap during vector growth.
\* This models descriptor storage and admission order, not TLS crypto.
EXTENDS Naturals, Resources
CONSTANTS PayFirst, KeepOld, FreeFirst, AdmitFirst
VARIABLES cap, slots, taken, decrypted, store, limit
vars == <<cap, slots, taken, decrypted, store, limit>>

Init ==
    /\ cap = 0 /\ slots = 0 /\ taken = 0 /\ decrypted = 0
    /\ store = Store(0)
    /\ limit \in {0, 3, 4, 11, 12}

Read ==
    /\ taken < 5
    /\ LET need == slots + 2
           grown == Larger(4, Larger(need, 2 * cap))
           extra == IF need <= cap THEN 0
                    ELSE IF KeepOld THEN grown ELSE grown - cap
           fits == store.reserved + extra <= limit
           s0 == Begin(store)
       IN /\ decrypted' = IF fits \/ ~AdmitFirst THEN decrypted + 1 ELSE decrypted
          /\ IF ~fits
             THEN /\ store' = s0
                  /\ UNCHANGED <<cap, slots, taken>>
             ELSE /\ taken' = taken + 1
                  /\ slots' = slots + 1
                  /\ IF need <= cap
                     THEN /\ cap' = cap /\ store' = s0
                     ELSE /\ cap' = grown
                          /\ LET s1 == IF PayFirst
                                       THEN Grow(Reserve(s0, extra), grown)
                                       ELSE Reserve(Grow(s0, grown), extra)
                                 refund == IF KeepOld THEN cap ELSE 0
                             IN store' = IF FreeFirst
                                         THEN Release(Shrink(s1, cap), refund)
                                         ELSE Shrink(Release(s1, refund), cap)
    /\ UNCHANGED limit

Drain ==
    /\ slots > 0
    /\ LET s0 == Begin(store)
       IN store' = IF FreeFirst THEN Release(Shrink(s0, cap), cap)
                   ELSE Shrink(Release(s0, cap), cap)
    /\ cap' = 0 /\ slots' = 0
    /\ UNCHANGED <<taken, decrypted, limit>>

Next == Read \/ Drain
Spec == Init /\ [][Next]_vars
TypeOK == /\ cap \in Nat /\ slots \in 0..cap
          /\ taken \in 0..5 /\ decrypted \in Nat
StoragePaid == Paid(store)
StorageWithinLimit == WithinLimit(store, limit)
StorageTracks == Tracks(store, cap)
RefusalPreservesKeys == decrypted = taken
=============================================================================
