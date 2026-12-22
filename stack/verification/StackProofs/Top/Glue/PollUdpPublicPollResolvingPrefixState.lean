import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressState
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncState
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTransports
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPullPhase
import StackProofs.Top.Glue.PollPublicRun

/-! # The public poll up to egress while cold wildcards wait: what each call did

Each receipt names the literal native call, the history before it and the history
at the sockets it returned. The reports of both transports are listed in the order
the calls handed them up. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

/-- `final` is `history` after calls that only deliver frames, hand reports up and
sync the sockets. They logged `added` and `lookupAdded` and reported `reports`. -/
structure ColdWildcardResolvingFollows (history final : ColdWildcardResolvingHistory)
    (added : ColdWildcardEgressEvents) (lookupAdded : List ColdWildcardLookupEvent)
    (reports : List TransportReport) : Prop where
  events : final.base.events = history.base.events.append added
  log : final.log = history.log ++ lookupAdded
  /-- No lookup was started, and none changed its token. -/
  tokens : ∀ i hop, final.lookups i = .resolving hop → history.lookups i = .resolving hop
  /-- The wildcard that waits for a token is the one that waited for it. -/
  heads : ∀ i hop, final.lookups i = .resolving hop → ∀ t ∈ history.base.tracked, t.occ.slot = i → t.pos = 0 →
    ∃ t' ∈ final.base.tracked, t'.occ = t.occ ∧ t'.pos = 0
  /-- A token goes only when Link gave the lookup up, or when the wildcard that
  waited no longer fits and that was reported. -/
  gone : ∀ t ∈ history.base.tracked, t.pos = 0 → ∀ hop, history.lookups t.occ.slot = .resolving hop →
    final.lookups t.occ.slot = .resolving hop ∨ .failed t.occ hop ∈ lookupAdded ∨
      .udp (.Sent (.Refused .DoesNotFit)) ∈ reports

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr

/-- The history after one native `sync_sockets_slow`, as in
`ColdWildcardResolvingSynced.at_`. -/
def ColdWildcardResolvingHistory.afterSync (history : ColdWildcardResolvingHistory)
    (s : iface.InterfaceOf R MB) (ss : Socks) (pre post : List ColdWildcardManyDrop)
    (esPre esPost : List RetainedUdpEvent) (oldAddrs : UdpEffect.AddressLists) : ColdWildcardResolvingHistory :=
  history.next
    ⟨esPre ++ [.configured (.configure
        { s4 := ss.udp.udp.source4, s6 := ss.udp.udp.source6, addrs := oldAddrs
          z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 })] ++
      esPost ++ [.refresh (udpSyncLive s.stack)],
      pullHistoryOfReports (coldWildcardOrdinaryReports
        (coldWildcardOwed ss.udp.udp history.base.refusal ++ coldWildcardDropReports (pre ++ post))),
      coldWildcardResolvingSyncEvents (udpSyncLive s.stack) ss.udp.udp history.base.refusal pre post
        history.base.tracked⟩
    (coldWildcardSynced (udpSyncLive s.stack) (pre ++ post) history.base.tracked) none
    (history.lookups.left (coldWildcardGone (pre ++ post)))
    (coldWildcardFailedLog history.lookups pre)

/-- A place where the native code syncs the sockets or leaves them. `reports` are
the ones both drains of the sync handed up. -/
inductive ColdWildcardResolvingSyncCall (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : iface.InterfaceOf R MB) (history : ColdWildcardResolvingHistory) (before : Socks) :
    ColdWildcardResolvingHistory → Socks → List TransportReport → Prop
  | kept (at_ : history.At udp c₀ facts₀ n before) :
      ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n s history before history before []
  | synced {after : Socks} {pre post : List ColdWildcardManyDrop} {esPre esPost : List RetainedUdpEvent}
      {oldAddrs : UdpEffect.AddressLists}
      (run : iface.InterfaceOf.sync_sockets_slow tcp udp s before = ok after)
      (receipt : ColdWildcardResolvingSynced tcp udp s before after c₀ facts₀ n history pre post esPre esPost
        oldAddrs) :
      ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n s history before
        (history.afterSync s before pre post esPre esPost oldAddrs) after
        (((coldWildcardOwed before.udp.udp history.base.refusal ++ coldWildcardDropReports pre).map Prod.fst ++
          (coldWildcardDropReports post).map Prod.fst).map .udp)

/-- Native `prepare_sockets_bootstrap`: the sync when the generation asks for it,
then the read of the acquisition flag. -/
inductive ColdWildcardResolvingPrepared (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : iface.InterfaceOf R MB) (history : ColdWildcardResolvingHistory) (before : Socks) (active : Bool) :
    ColdWildcardResolvingHistory → Socks → List TransportReport → Prop
  | mk {needs : Bool} {synced after : Socks} {final : ColdWildcardResolvingHistory} {reports : List TransportReport}
      (test : facade.needs_config_sync before.config_gen s.stack.config_gen = ok needs)
      (run : (if needs then iface.InterfaceOf.sync_sockets_slow tcp udp s before else ok before) = ok synced)
      (sync : ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n s history before final synced reports)
      (refresh : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp synced = ok (active, after))
      (at_ : final.At udp c₀ facts₀ n after) :
      ColdWildcardResolvingPrepared tcp udp c₀ facts₀ n s history before active final after reports

/-- Native `pull_transports`, with TCP's reports and then UDP's. -/
structure ColdWildcardResolvingTransportsPulled (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (tick : U64)
    (history : ColdWildcardResolvingHistory) (before : Socks) (final : ColdWildcardResolvingHistory) (after : Socks)
    (reports : List TransportReport) : Prop where
  run : sockets.upper.SocketSet.pull_transports tcp udp before tick = ok after
  calls : ∃ tcpReads middle, TcpPullReportReads tcp tick before.tcp tcpReads middle ∧
    middle.host.reports_owed = false ∧ TransportPullCalls tcp udp tick before tcpReads middle after.udp_quiet after ∧
    ((after.udp_quiet = true ∧ after.udp = before.udp ∧ final = history ∧ history.base.refusal = none ∧
        reports = transportReports (tcpReads.map (·.1)) []) ∨
      (after.udp_quiet = false ∧ ∃ reads last,
        ColdWildcardPullAllDone udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n tick history final
          before.udp.udp after.udp.udp reads last ∧
        reports = transportReports (tcpReads.map (·.1)) (udpPullReports (reads.map (·.answer)))))
  at_ : final.At udp c₀ facts₀ n after
  free : after.udp.udp.send_error = none

/-- Native `pull_phase`: the link notices one by one, both transports at that
stack's clock, IP's addresses, and the sync when they changed. `tagged` are the
ordinary packets queued before the call. -/
inductive ColdWildcardResolvingPullPhase (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (start : iface.InterfaceOf R MB) (history : ColdWildcardResolvingHistory)
    (tagged : List (Usize × Udp.Host.PendingSend)) (before : Socks) :
    Bool → iface.InterfaceOf R MB → ColdWildcardResolvingHistory → Socks → List TransportReport → Prop
  | mk {lower : Stack R MB} {final : iface.InterfaceOf R MB} {notified pulled after : Socks} {changed : Bool}
      {noticed taken last : ColdWildcardResolvingHistory} {tagged' : List (Usize × Udp.Host.PendingSend)}
      {notices : List Ab} {transports synced : List TransportReport}
      (notice : ColdWildcardResolvingNoticePhase tcp udp c₀ facts₀ n start.stack history tagged before
        lower noticed tagged' notified notices)
      (entries : UdpEntriesNoted udp before.udp notified.udp (udpReportNotes notices))
      (transport : ColdWildcardResolvingTransportsPulled tcp udp c₀ facts₀ n lower.last_now noticed notified taken
        pulled transports)
      (refreshed : Stack.sync6 lower = ok (changed, final.stack))
      (fields : final = { start with stack := final.stack })
      (native : PullPhaseSocketSync tcp udp final pulled changed after)
      (sync : ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n final taken pulled last after synced) :
      ColdWildcardResolvingPullPhase tcp udp c₀ facts₀ n start history tagged before
        pulled.udp_quiet final last after (notices.map .udp ++ transports ++ synced)

/-- The public poll from the sockets its first sync left to the literal input of
egress, on the usual path and while an IPv4 address is acquired. -/
inductive ColdWildcardResolvingToEgress (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (cfg : iface.InterfaceOf R MB) (eff : time.Instant) (dev : D) (history : ColdWildcardResolvingHistory)
    (synced : Socks) : Input → ColdWildcardResolvingHistory → List TransportReport → Prop
  | regular {isIp beforeRx received quiet : Bool} {beforeRxIface rxIface finalIface : iface.InterfaceOf R MB} {rxDev : D}
      {beforeRxSockets rxSockets after : Socks} {firstTagged tagged : List (Usize × Udp.Host.PendingSend)}
      {events : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
      {pulled final : ColdWildcardResolvingHistory}
      {first last : List TransportReport}
      (firstPull : iface.InterfaceOf.pull_phase tcp udp cfg synced =
        ok (beforeRx, beforeRxIface, beforeRxSockets))
      (firstPhase : ColdWildcardResolvingPullPhase tcp udp c₀ facts₀ n cfg history firstTagged synced
        beforeRx beforeRxIface pulled beforeRxSockets first)
      (rx : iface.ingress.InterfaceOf.receive_frames isIp false driver tcp udp beforeRxIface eff dev beforeRxSockets =
        ok (received, rxIface, rxDev, rxSockets))
      (arrived : ColdWildcardResolvingIngress udp c₀ facts₀ n pulled tagged beforeRxSockets rxSockets events pulls)
      (pull : iface.InterfaceOf.pull_phase tcp udp rxIface rxSockets = ok (quiet, finalIface, after))
      (phase : ColdWildcardResolvingPullPhase tcp udp c₀ facts₀ n rxIface
        (pulled.next ⟨events, pulls, []⟩ pulled.base.tracked pulled.base.refusal pulled.lookups []) tagged
        rxSockets quiet finalIface final after last) :
      ColdWildcardResolvingToEgress driver tcp udp c₀ facts₀ n cfg eff dev history synced
        ⟨⟨finalIface, rxDev, after⟩, eff, isIp, received, quiet⟩ final (first ++ last)
  | acquiring {firstActive beforeRx active received afterRx isIp : Bool}
      {firstSockets beforeRxSockets waiting rxSockets after : Socks}
      {beforeRxIface rxIface finalIface : iface.InterfaceOf R MB} {rxDev : D} {acquiring cleared : Stack R MB}
      {firstTagged tagged : List (Usize × Udp.Host.PendingSend)}
      {events : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
      {pulled prepared final : ColdWildcardResolvingHistory} {first middle last : List TransportReport}
      (refresh : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp synced = ok (firstActive, firstSockets))
      (firstPull : iface.InterfaceOf.pull_phase tcp udp cfg firstSockets =
        ok (beforeRx, beforeRxIface, beforeRxSockets))
      (firstPhase : ColdWildcardResolvingPullPhase tcp udp c₀ facts₀ n cfg history firstTagged firstSockets
        beforeRx beforeRxIface pulled beforeRxSockets first)
      (prepare : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp beforeRxIface beforeRxSockets =
        ok (active, waiting))
      (ready : ColdWildcardResolvingPrepared tcp udp c₀ facts₀ n beforeRxIface pulled beforeRxSockets active
        prepared waiting middle)
      (acquire : Stack.set_acquiring4 beforeRxIface.stack active = ok acquiring)
      (rx : iface.ingress.InterfaceOf.receive_frames false true driver tcp udp
        { beforeRxIface with stack := acquiring } eff dev waiting = ok (received, rxIface, rxDev, rxSockets))
      (arrived : ColdWildcardResolvingIngress udp c₀ facts₀ n prepared tagged waiting rxSockets events pulls)
      (clear : Stack.set_acquiring4 rxIface.stack false = ok cleared)
      (lastPull : iface.InterfaceOf.pull_phase tcp udp { rxIface with stack := cleared } rxSockets =
        ok (afterRx, finalIface, after))
      (lastPhase : ColdWildcardResolvingPullPhase tcp udp c₀ facts₀ n { rxIface with stack := cleared }
        (prepared.next ⟨events, pulls, []⟩ prepared.base.tracked prepared.base.refusal prepared.lookups []) tagged
        rxSockets afterRx finalIface final after last)
      (medium : Stack.is_ip_medium finalIface.stack = ok isIp) :
      ColdWildcardResolvingToEgress driver tcp udp c₀ facts₀ n cfg eff dev history synced
        ⟨⟨finalIface, rxDev, after⟩, eff, isIp, received, false⟩ final (first ++ middle ++ last)

end StackGlue.Poll
