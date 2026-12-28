import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingRefill
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedMark
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedNative

/-! # Native UDP `failed_v6` while cold wildcards wait

The call marks every row that waits for the token, a wildcard's or an ordinary
packet's. If no SEND error is owed it then takes the first failed first entry. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem ColdWildcardLookup.fail_ne_none {token : U128} {l : ColdWildcardLookup} :
    l.fail token ≠ .none ↔ l ≠ .none := by
  cases l with
  | none => exact Iff.rfl
  | failed _ => exact Iff.rfl
  | resolving hop => by_cases eq : hop = token <;> simp [ColdWildcardLookup.fail, eq]

theorem ColdWildcardLookup.fail_hop (token : U128) (l : ColdWildcardLookup) : (l.fail token).hop? = l.hop? := by
  cases l with
  | none | failed _ => rfl
  | resolving hop => by_cases eq : hop = token <;> simp [ColdWildcardLookup.fail, ColdWildcardLookup.hop?, eq]

end StackGlue.Poll
