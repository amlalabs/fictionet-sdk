import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixState

/-! # `poll_egress` while cold wildcards may wait: the calls before its loop

The receipts are the ones of the public poll's own sync, pull and acquisition
calls. `poll_egress` receives no frame between them. The history may have no
lookup waiting: that is the ordinary and the owing stage. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The history over the calls of `StandaloneEgressEntry`, with the reports both
transports handed up in them, in order. `tagged` are the ordinary packets queued
before the pull. -/
inductive StandaloneEgressResolving (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (cfg : iface.InterfaceOf R MB) (history : ColdWildcardResolvingHistory) (before : Socks) :
    Socks → iface.InterfaceOf R MB → Socks → ColdWildcardResolvingHistory → List TransportReport → Prop where
  /-- With or without a sync. When the generations agree, `before` is `synced`. -/
  | pulled {synced last : Socks} {final : iface.InterfaceOf R MB} {quiet : Bool}
      {first reached : ColdWildcardResolvingHistory} {tagged : List (Usize × Udp.Host.PendingSend)}
      {syncReports pullReports : List TransportReport}
      (sync : ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n cfg history before first synced syncReports)
      (pull : iface.InterfaceOf.pull_phase tcp udp cfg synced = ok (quiet, final, last))
      (phase : ColdWildcardResolvingPullPhase tcp udp c₀ facts₀ n cfg first tagged synced quiet final reached last
        pullReports) :
      StandaloneEgressResolving tcp udp c₀ facts₀ n cfg history before synced final last reached
        (syncReports ++ pullReports)
  /-- A socket acquires its IPv4 address. The second sync runs when the pull
  changed the generation. -/
  | acquiring {synced refreshed pulled last : Socks} {final : iface.InterfaceOf R MB} {firstActive quiet active : Bool}
      {first middle reached : ColdWildcardResolvingHistory} {tagged : List (Usize × Udp.Host.PendingSend)}
      {syncReports pullReports lastReports : List TransportReport}
      (sync : ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n cfg history before first synced syncReports)
      (refresh : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp synced = ok (firstActive, refreshed))
      (pull : iface.InterfaceOf.pull_phase tcp udp cfg refreshed = ok (quiet, final, pulled))
      (phase : ColdWildcardResolvingPullPhase tcp udp c₀ facts₀ n cfg first tagged refreshed quiet final middle pulled
        pullReports)
      (prepare : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp final pulled = ok (active, last))
      (prepared : ColdWildcardResolvingPrepared tcp udp c₀ facts₀ n final middle pulled active reached last
        lastReports) :
      StandaloneEgressResolving tcp udp c₀ facts₀ n cfg history before synced final last reached
        (syncReports ++ pullReports ++ lastReports)

end StackGlue.Poll
