import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryEmitNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySelected
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressState
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect

/-! # Native `emit` of an ordinary send, next to queued cold wildcards

The chosen send leaves its row and the ordinary run. Every tracked wildcard stays,
in order; those on that row move up one index. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardOrdinaryEmit

/-- The run after one ordinary send left: `tagged'` is still queued. -/
abbrev udpRunSent (q : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)) : RunWithConfig :=
  { res := coldWildcardRunWith q.res tagged' (q.res.udp.host.sent + 1) [], live := q.live }

end ColdWildcardOrdinaryEmit

end StackGlue.Poll
