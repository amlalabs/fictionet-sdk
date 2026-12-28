import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryEmit
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedMark
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedFirst
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietHeads
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunFacts

/-! # IP refused an ordinary send, next to queued cold wildcards

Native `unsent` takes the chosen send off its row and the ordinary run, and the
report slot owes its refusal. Every tracked wildcard stays, in order; those on
that row move up one index. The next native pull hands the refusal up. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- IP is asked for `sent`, the ordinary send `packet`, and refuses it with `why`. -/
abbrev udpRefusedEvents (c₀ : Cfg) (q : RunWithConfig) (packet : Udp.Host.PendingSend)
    (src : Udp.Host.Address) (sent : Udp.Host.IpSend)
    (why : fictionet_interface_datagrams.SendRefusal) : List RetainedUdpEvent :=
  [.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent,
    .configured (.pull (.base (.ordinary (.takeError (ipSendRefusalOf why)))))]

/-- The run after that: `tagged'` is still queued, and the refusal is owed. -/
abbrev udpRunRefused (q : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend))
    (why : fictionet_interface_datagrams.SendRefusal) : RunWithConfig :=
  { res := coldWildcardRunWith q.res tagged' (q.res.udp.host.sent + 1) [ipSendRefusalOf why], live := q.live }

end StackGlue.Poll
