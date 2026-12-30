import IpLayer.Top.Runs.FinishWitness
import StackProofs.Acceptance.ControlOwed
import IpLayer.Top.Runs.TakenState

/-! # A message to a router the host does not know

The host of the witnesses for the IPv4 arrivals that make no message: 192.0.2.2/24, no router and no
route (`IpLayerTop.FinishWitness.start`). `stray_refused`: whatever such an event says, `RoutedOwn`
refuses a record in which it made a message to 198.51.100.1 by 192.0.2.9. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerHost IpLayerTop IpLayerTop.FinishWitness StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

/-- The host with the record `q`. -/
def hostWith (q : Whole.State) : IpEvolvedState := { start with q := q }

/-- A message of 192.0.2.2 to 198.51.100.1, by 192.0.2.9. -/
def stray : StackBoundary.Frame :=
  { bytes := [0x45, 0, 0, 20, 0, 0, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 198, 51, 100, 1], nextHop := [192, 0, 2, 9]
    tos := 0 }

theorem stray_refused {q q' : Whole.State} {e : IpNativeRoutedEv} (some_ : wholeEvent e ≠ none)
    (nothing : takenIn e = {}) (paths : q.paths = start.q.paths)
    (config : (hostWith q).hostConfig settings = start.hostConfig settings) (made : q'.owed = q.owed ++ [stray]) :
    ¬ RoutedOwn settings (hostWith q) (hostWith q') e := by
  intro routed
  obtain ⟨now, -, host, seen, first⟩ := routed some_ [stray] made stray (List.mem_singleton.mpr rfl)
  replace seen := seen.resolve_right fun six => absurd six.1 (by decide)
  rw [nothing, hostConfigTaking_none, config] at seen
  have routers : defaultGateways host false = defaultGateways (start.hostConfig settings) false := by
    rw [seen, seenBy]; split <;> rfl
  change OrderedFirstHopWithStatic host [] [] q.paths now _ _ at first
  rw [ite_eq_right (by decide), paths] at first
  generalize there : stray.nextHop = hop at first
  cases first with
  | onLink => exact absurd there (by decide)
  | cached e _ found => cases found
  | static4 router _ _ _ row => exact nomatch row
  | static6 _ six => cases six
  | byDefault _ _ _ _ listed => exact absurd (routers ▸ listed) (by subst there; decide +kernel)

end StackGlue.Poll
