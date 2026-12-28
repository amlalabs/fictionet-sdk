import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingTable
import UdpLayer.Lemmas.Sim.SelectCongr

/-! # A table with lookups and the old relation without them

`ColdWildcardManyResolvingState.ready` takes the lookups off, and
`ColdWildcardResolvingHistory.At.of_ready` puts them back after a native call.
`coldWildcardResolving_prepare_some` reads a native `prepare` that has a SEND. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- A row that still has a lookup is another row, with the lookup it had. -/
theorem ColdWildcardLookups.set_none_some {lookups : ColdWildcardLookups} {i j : Usize}
    (some_ : lookups.set i .none j ≠ .none) : j ≠ i ∧ lookups.set i .none j = lookups j := by
  have other : j ≠ i := fun h => some_ (by rw [h]; exact ColdWildcardLookups.set_same ..)
  exact ⟨other, ColdWildcardLookups.set_other _ other⟩

theorem ColdWildcardLookups.set_none_sound {lookups : ColdWildcardLookups}
    (sound : ∀ i hop, lookups i ≠ .failed hop) (k : Usize) : ∀ i hop, lookups.set k .none i ≠ .failed hop := by
  intro i hop failed
  rw [(ColdWildcardLookups.set_none_some (by rw [failed]; intro h; cases h)).2] at failed
  exact sound i hop failed

theorem ColdWildcardLookupsLogged.set_none {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    {log : List ColdWildcardLookupEvent} (logged : ColdWildcardLookupsLogged tracked lookups log) (k : Usize) :
    ColdWildcardLookupsLogged tracked (lookups.set k .none) log := by
  intro i hop some_
  rw [(ColdWildcardLookups.set_none_some (lookups := lookups) (i := k) (j := i)
    (fun h => by rw [h] at some_; cases some_)).2] at some_
  exact logged i hop some_

end StackGlue.Poll
