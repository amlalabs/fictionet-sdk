import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront

/-! # The items of the layer boundary in the one log -/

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

end StackGlue.Poll
