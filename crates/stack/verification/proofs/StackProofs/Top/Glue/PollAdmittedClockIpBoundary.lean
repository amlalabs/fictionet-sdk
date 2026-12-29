import StackProofs.Top.Glue.PollConfiguredBoundaryLessons
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted

/-! Native IP resolution callbacks preserve the admitted-clock IP relation. -/

open Aeneas Aeneas.Std fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip.Host
open Machines Machines.Calls StackHeadlineJoin

set_option autoImplicit false

namespace StackGlue.Poll

/-- The native IP boundary witness is available across the full supported MTU range. -/
theorem ipNativeEvolvedBoundaryWitness
    {im : IpMemory} {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : IpLayerTop.StartSix} {ctor : Whole.State → Prop} :
    IpBoundaryWitness im (IpNativeEvolvedRel c e4 g4 g6 six ctor) := by
  apply IpBoundaryWitness.of_owes_and_fields
  · rintro _ _ _ ⟨_, _, _, _, _, _, atIp⟩
    exact ⟨_, atIp.inv.owed⟩
  · intro _ _ _ deferAt retry rel
    exact rel.with_retry deferAt retry
  · rintro s l h ⟨cfg, addrs4, addrs6, routes4, routes6, state, atIp⟩
    refine ⟨cfg, addrs4, addrs6, routes4, routes6, state,
      { atIp with inv := atIp.inv.with_failed_v6 0#u128, kept := ?_ }⟩
    by_cases empty : s.failed_v6 = 0#u128
    · simpa [empty] using atIp.kept
    · simpa [empty] using kept_append_failedUp atIp.kept s.failed_v6.val
  · rintro _ _ _ token ⟨cfg, addrs4, addrs6, routes4, routes6, state, atIp⟩
    exact ⟨cfg, addrs4, addrs6, routes4, routes6, state,
      { atIp with kept := kept_append_failed atIp.kept token.val rfl }⟩
  · rintro _ _ _ _ token ⟨cfg, addrs4, addrs6, routes4, routes6, state, atIp⟩
    exact ⟨cfg, addrs4, addrs6, routes4, routes6, state,
      { atIp with kept := kept_insert_waiting_before_deferred atIp.kept token.val rfl }⟩

#print axioms ipNativeEvolvedBoundaryWitness

end StackGlue.Poll
