import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront

/-! # The one history of a step that asked IP for a SEND

`PublicSourceHistory.extended` puts a step's run events and log items after a
history. `PublicSourceHistory.OnRows.prepared` names the head native `prepare`
took, at the state it left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem publicLayerLog_model (items : List UdpPullHistoryItem) :
    (publicLayerLog items).model = items.map PublicUdpHistoryItem.layerEvent ∧ (publicLayerLog items).lookups = [] := by
  constructor <;>
  · induction items with
    | nil => rfl
    | cons item rest ih => first | exact congrArg (_ :: ·) ih | exact ih

theorem PublicSourceLookupsLogged.more {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries lookups log)
    (later : List PublicSourceLookupEvent) : PublicSourceLookupsLogged entries lookups (log ++ later) :=
  fun i hop some_ => let ⟨e, he, slot, pos, source, logged⟩ := old i hop some_
    ⟨e, he, slot, pos, source, List.mem_append_left _ logged⟩

theorem PublicSourceLookupsLogged.settled {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries lookups log) :
    PublicSourceLookupsLogged (entries.map (·.settled)) lookups log :=
  old.map (·.settled) fun e => ⟨e.settled_occ, e.settled_pos⟩

/-- The entry `e` started to wait for `hop`. -/
theorem PublicSourceLookupsLogged.waits {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries lookups log)
    {e : PublicSourceEntry} (queued : e ∈ entries) (head : e.pos = 0) (source : addresses.Address) (hop : U128) :
    PublicSourceLookupsLogged entries (lookups.set e.slot (.resolving hop)) (log ++ [.waits e.occ source hop]) := by
  intro i hop' some_
  by_cases here : i = e.slot
  · subst here
    rw [show lookups.set e.slot (.resolving hop) e.slot = _ from Function.update_self ..] at some_
    obtain rfl := Option.some.inj some_
    exact ⟨e, queued, rfl, head, source, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
  · rw [show lookups.set e.slot (.resolving hop) i = lookups i from Function.update_of_ne here ..] at some_
    exact old.more _ i hop' some_

/-- Nothing waited on row `i`. -/
theorem ColdWildcardLookups.set_idle {lookups : ColdWildcardLookups} {i : Usize} (idle : lookups i = .none) :
    lookups.set i .none = lookups := by
  rw [← idle]; exact Function.update_eq_self ..

end StackGlue.Poll
