import Http1Refines.Assemble
import Http1Refines.Wake
import Http1Refines.Clock

/-!
# What is left

`http1_refines_units`: `Machines.Refines` for the translated engine, with the
contracts that are proved (`wake_later`, `clock`) and the two assemblies
(`settle_of`, `advance_of`) put in. Its hypotheses are the contracts still
owed: one for each unit's function, and `Contract.Ends`. When the list is
empty this is the engine's refinement theorem.
-/

namespace Http1Machine

open Machines Aeneas Aeneas.Std

set_option autoImplicit false

variable {B H K C ε : Type} {HEAD LINES PENDING USER WIRE : Usize}

theorem http1_refines_units (W : World B H K C) (X : Codec K C ε HEAD LINES)
    (time : Contract.Time W X PENDING USER WIRE)
    (roomBelow : Contract.RoomBelow W X PENDING USER WIRE)
    (takeBelow : Contract.TakeBelow W X PENDING USER WIRE)
    (room : Contract.Room W X PENDING USER WIRE)
    (release : Contract.Release W X PENDING USER WIRE)
    (failed : Contract.TransportFailed W X PENDING USER WIRE)
    (drive : Contract.Drive W X PENDING USER WIRE)
    (receive : Contract.Receive W X PENDING USER WIRE)
    (ends : Contract.Ends ε)
    (takesCommand : Contract.TakesCommand W X PENDING USER WIRE)
    (roomAbove : Contract.RoomAbove W X PENDING USER WIRE)
    (command : Contract.Command W X PENDING USER WIRE)
    (wake : Contract.Wake W X PENDING USER WIRE)
    (holdsUp : Contract.HoldsUp W X PENDING USER WIRE)
    (holdsDown : Contract.HoldsDown W X PENDING USER WIRE)
    (giveUp : Contract.GiveUp W X PENDING USER WIRE)
    (giveDown : Contract.GiveDown W X PENDING USER WIRE) (P : Setup ε) :
    Machines.Refines (layer W HEAD LINES PENDING USER WIRE) (machine W P) (RelOver W X) :=
  http1_refines_of W X time roomBelow takeBelow
    (settle_of W X (advance_of W X room release failed drive receive) ends)
    takesCommand roomAbove command wake holdsUp holdsDown giveUp giveDown (wake_later ε)
    (clock ε) P

#print axioms http1_refines_units

end Http1Machine
