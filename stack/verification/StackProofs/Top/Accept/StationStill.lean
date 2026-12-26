import StackProofs.Top.Accept.CarriedRead
import StackProofs.Top.Glue.PollNetTraceStationCallWrites

/-! # The station's address stays without a setter

`station_still`: between two states with no call of the setter in between, Link has the same address on Ethernet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

private theorem linkAddress_still {c : _root_.Link.Calls.Config} {log since : List LinkConfigEv}
    (still : ∀ address, .directSetAddress address ∉ since) : linkAddress c (log ++ since) = linkAddress c log := by
  unfold linkAddress
  rw [List.foldl_append]
  generalize List.foldl _ _ log = now
  induction since generalizing now with
  | nil => rfl
  | cons ev rest ih =>
    have later := fun address inside => still address (List.mem_cons_of_mem _ inside)
    cases ev with
    | directSetAddress address => exact absurd List.mem_cons_self (still address)
    | _ => exact ih later now

variable {p : PublicProfile} {a b : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}

theorem station_still (reached : PublicReached p a m) (there : PublicReached p b next) (follows : m.Follows seen next)
    (still : ∀ address, .directSetAddress address ∉ PublicObservation.linkSteps seen)
    (ethernet : m.base.medium = .Ethernet) :
    b.ifaceState.stack.link.address = a.ifaceState.stack.link.address := by
  have was := (reached.station_at (reached.lower.medium.trans ethernet)).1
  have now := (there.station_at (there.lower.medium.trans (follows.base ▸ ethernet))).1
  rw [follows.base, follows.linkLog, linkAddress_still still, was] at now
  exact Std.Array.ext _ _ (List.map_injective_iff.mpr ofWire_injective now).symm

end StackAccept
