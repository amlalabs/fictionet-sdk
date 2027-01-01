import StackProofs.Top.Glue.PollNetTraceStationCallStep
import StackProofs.Top.Glue.PollNetTraceLinkStationModelWrites
import StackProofs.Top.Glue.PollNetTraceStationCallPublish

/-! # What a reached state writes after the setter

Each frame on Ethernet has the station address the Link log gives then. After a setter
that is the address it set, up to the next one, also for what was owed before the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {model : PublicModel p}

/-- After a setter, and whatever else the Link did since, the address is the one it set. -/
theorem linkAddress_since_set {c₀ : _root_.Link.Calls.Config} {l since : List LinkConfigEv}
    {address : Std.Array U8 6#usize} {individual : _root_.Link.Eth.isGroup (macOf address) = false}
    (no_other : ∀ other, .directSetAddress other ∉ since) :
    linkAddress c₀ (l ++ setAddressEv address individual :: since) = .ofMac (macOf address) individual := by
  unfold linkAddress
  rw [List.foldl_append, List.foldl_cons]
  change List.foldl _ (LinkStationAddress.ofMac (macOf address) individual) since = _
  generalize LinkStationAddress.ofMac (macOf address) individual = set
  induction since generalizing set with
  | nil => rfl
  | cons ev rest ih =>
    rw [List.foldl_cons]
    cases ev with
    | directSetAddress other => exact absurd List.mem_cons_self (no_other other)
    | _ => exact ih (fun other held => no_other other (List.mem_cons_of_mem _ held)) set

/-- The native Link has the address of its log. -/
theorem PublicReached.station_at (reached : PublicReached p state model)
    (ethernet : state.ifaceState.stack.link.medium = .Ethernet) :
    LinkAddressAt model.base.linkCfg model.linkLog state.ifaceState.stack.link := by
  have fixed := reached.lower.medium.symm.trans ethernet
  have at_ : LinkAddressAt model.base.linkCfg model.linkLog (unlimitedStack state.ifaceState.stack).link :=
    reached.lower.lower.elim (publicStage_address_at fixed ·.link) (publicRel_address_at fixed ·.link)
  rwa [LinkAddressAt, LinkLayerTop.limited_address] at at_

#print axioms linkAddress_since_set
#print axioms PublicReached.station_at
end StackGlue.Poll
