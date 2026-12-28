import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingReady
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedMark
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedFirst
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunFacts

/-! # The pulls of a drain with no SEND error owed, and what they keep

`ColdWildcardResolvingPullMove` is one pull, and `ColdWildcardResolvingPullKeeps` what
the pulls of one drain leave of the lookups. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section QuietPull

variable {UM U P Rows Addr : Type}
local notation "ManyAt" => ColdWildcardManyAt UM U P Rows Addr

/-! ### What one pull and a drain keep -/

theorem ColdWildcardManyPullTotals.trans {a mid b : ManyAt} {first rest : List (layer.Pulled Ab × ColdWildcardPullSource)}
    (one : ColdWildcardManyPullTotals a mid first) (noRefusal : mid.refusal = none) (some_ : first ≠ [])
    (more : ColdWildcardManyPullTotals mid b rest) : ColdWildcardManyPullTotals a b (first ++ rest) := by
  obtain ⟨el, events⟩ := one.events
  obtain ⟨el', events'⟩ := more.events
  have owed := more.owed
  rw [noRefusal] at owed
  exact { events := ⟨el ++ el', by rw [events', events, List.append_assoc]⟩
          history := by rw [more.history, one.history, List.flatMap_append, List.append_assoc]
          log := by rw [more.log, one.log, List.flatMap_append, List.append_assoc]
          answers := fun o ho => (List.mem_append.mp ho).elim (one.answers o) (more.answers o)
          wildcards := by
            refine one.wildcards.trans ?_
            rw [List.filterMap_append, List.append_assoc]
            exact more.wildcards.append_left _
          order := more.order.trans one.order
          owed := by rw [List.filterMap_append, one.owed, owed]; simp [some_] }

end QuietPull

end StackGlue.Poll
