------------------------- MODULE SessionState -------------------------
EXTENDS Naturals, Resources

\* One unit is the concrete protocol enum allocation. Nested certificate,
\* transcript and cache storage is outside this component model. StateBox
\* keeps payment through dispatch errors and transfers it to KernelBox.
CONSTANTS PayFirst, FreeFirst, KeepExport, KeepShare, KeepRefused
VARIABLES storage, owner, phase, other, returned, refused, before
vars == <<storage, owner, phase, other, returned, refused, before>>

Init == /\ storage = Store(0)
        /\ owner = "none"
        /\ phase = 0
        /\ other = 0
        /\ returned = FALSE
        /\ refused = FALSE
        /\ before = 0

Occupy == /\ other = 0 /\ storage.reserved = 0
          /\ other' = 1
          /\ UNCHANGED <<storage, owner, phase, returned, refused, before>>
FreeOther == /\ other = 1 /\ other' = 0
             /\ UNCHANGED <<storage, owner, phase, returned, refused, before>>

Admit == /\ owner = "none" /\ ~returned /\ other = 0
         /\ storage.reserved = 0
         /\ storage' = IF PayFirst THEN Reserve(Begin(storage), 1)
                        ELSE Grow(Begin(storage), 1)
         /\ owner' = IF PayFirst THEN "reserved" ELSE "connection"
         /\ refused' = FALSE
         /\ UNCHANGED <<phase, other, returned, before>>
Allocate == /\ owner = "reserved"
            /\ storage' = Grow(Begin(storage), 1)
            /\ owner' = "connection"
            /\ UNCHANGED <<phase, other, returned, refused, before>>
Refuse == /\ owner = "none" /\ ~returned /\ other = 1
          /\ before' = phase /\ refused' = TRUE
          /\ phase' = IF KeepRefused THEN phase ELSE phase + 1
          /\ UNCHANGED <<storage, owner, other, returned>>
Dispatch == /\ owner = "connection" /\ phase < 2
            /\ phase' = phase + 1
            /\ UNCHANGED <<storage, owner, other, returned, refused, before>>
Export == /\ owner = "connection"
          /\ owner' = "kernel"
          /\ storage' = IF KeepExport THEN Begin(storage)
                         ELSE Release(Begin(storage), storage.reserved)
          /\ UNCHANGED <<phase, other, returned, refused, before>>
Drop == /\ owner \in {"connection", "kernel"}
        /\ owner' = "gone"
        /\ storage' = IF FreeFirst
                       THEN Release(Shrink(Begin(storage), 1), storage.reserved)
                       ELSE Shrink(Release(Begin(storage), storage.reserved), 1)
        /\ UNCHANGED <<phase, other, returned, refused, before>>
ReturnShare == /\ ~returned
               /\ IF KeepShare THEN owner = "gone" ELSE owner \in {"kernel", "gone"}
               /\ returned' = TRUE
               /\ UNCHANGED <<storage, owner, phase, other, refused, before>>

Next == Occupy \/ FreeOther \/ Admit \/ Allocate \/ Refuse \/ Dispatch \/ Export \/ Drop \/ ReturnShare
Spec == Init /\ [][Next]_vars
StatePaid == Paid(storage)
StateWithinLimit == WithinLimit(storage, 1) /\ storage.reserved + other <= 1
StateTracks == Tracks(storage, IF owner \in {"connection", "kernel"} THEN 1 ELSE 0)
RefusalPreservesState == refused => phase = before
ShareWaitsForOwners == returned => storage.held = 0 /\ storage.reserved = 0
=======================================================================
