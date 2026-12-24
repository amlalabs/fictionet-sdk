import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyOrdinaryWaitResolutionDrain
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingDrain
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressEntries
import StackProofs.Effect.Stack.DrainLinkUpLoop

/-! # Receiving frames and link notices while cold wildcards wait for a lookup

A received frame changes no send queue and no lookup. A link notice can fail a
lookup, and then each row that waits for it loses its first entry. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the first entry of row `i` leaves behind when its lookup has failed: its
refusal is owed, then one pull hands it up. A wildcard's goes to the wildcard
log, any other packet's to the ordinary run. -/
def coldWildcardFailedRowEvents (tracked : List ColdWildcardTracked) (i : Usize) : ColdWildcardEgressEvents :=
  match coldWildcardOccAt tracked i 0 with
  | some occ => ⟨[], [], [.unsentRefusal occ .AddressUnreachable6,
      .drainUnsentRefusal occ .AddressUnreachable6 (udpRefusalReport i .AddressUnreachable6)]⟩
  | none => udpFailedRowsEvents [i]

/-- The rows in order. -/
def coldWildcardFailedRowsEvents (tracked : List ColdWildcardTracked) (failed : List Usize) :
    ColdWildcardEgressEvents :=
  failed.foldr (fun i later => (coldWildcardFailedRowEvents tracked i).append later) .empty

/-- The wildcards refused among the rows `failed`, with their lookups, in order. -/
def coldWildcardRefusedLookups (tracked : List ColdWildcardTracked) (lookups : ColdWildcardLookups)
    (failed : List Usize) : List ColdWildcardLookupEvent :=
  failed.filterMap fun i => do return .refused (← coldWildcardOccAt tracked i 0) (← (lookups i).hop?)

/-- The trackers after the first entry of each row in `failed` left. A wildcard
that was first is gone, and one behind it is one place nearer the front. -/
def coldWildcardHeadsGone (failed : List Usize) (tracked : List ColdWildcardTracked) :
    List ColdWildcardTracked :=
  coldWildcardAfterDrops (fun i => if i ∈ failed then 1 else 0) tracked

/-- The ordinary packets still queued after the first entry of each row in
`failed` left. -/
def coldWildcardOrdinaryLeft (tracked : List ColdWildcardTracked) (failed : List Usize)
    (tagged : List (Usize × Udp.Host.PendingSend)) : List (Usize × Udp.Host.PendingSend) :=
  udpHeadsRemoved (failed.filter fun i => !coldWildcardAt tracked i 0) tagged

/-- The history after the lookup `token` failed: the notice, the refusal `owed`
before it, then the rows in `failed`. -/
def ColdWildcardResolvingHistory.afterFailedLookup (history : ColdWildcardResolvingHistory) (token : U64)
    (slot : Usize) (owed : Option fictionet_interface_datagrams.SendRefusal) (failed : List Usize) :
    ColdWildcardResolvingHistory :=
  history.next
    ((ColdWildcardEgressEvents.append ⟨[retainedFailedV6 token], [.failed token.val], []⟩
      (coldWildcardOwedReportEvents slot owed history.base.refusal)).append
      (coldWildcardFailedRowsEvents history.base.tracked failed))
    (coldWildcardHeadsGone failed (history.base.tracked.map (·.settled))) none
    (fun i => ((history.lookups i).fail token).drained)
    (coldWildcardLookupFailures history.base.tracked history.lookups token ++
      coldWildcardRefusedLookups history.base.tracked history.lookups failed)

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- `At`, with the ordinary packets that are queued. -/
def ColdWildcardResolvingHistory.AtQueued (history : ColdWildcardResolvingHistory)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (set : Socks)
    (tagged : List (Usize × Udp.Host.PendingSend)) : Prop :=
  set.udp.count = n ∧ ColdWildcardLookupsLogged history.base.tracked history.lookups history.log ∧
    ∃ q, ColdWildcardManyResolvingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      set.udp.udp history.base.events.ordinary history.base.events.pulls q tagged history.base.tracked
      history.lookups history.base.refusal

theorem ColdWildcardResolvingHistory.at_iff_queued {history : ColdWildcardResolvingHistory}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {set : Socks} : history.At udp c₀ facts₀ n set ↔ ∃ tagged, history.AtQueued udp c₀ facts₀ n set tagged :=
  ⟨fun ⟨count, logged, q, tagged, st⟩ => ⟨tagged, count, logged, q, st⟩,
   fun ⟨tagged, count, logged, q, st⟩ => ⟨count, logged, q, tagged, st⟩⟩

/-- What the socket callbacks of received frames did from `before` to `after`.
The UDP boundary and the ordinary run gained `pulls` and `events`. Every queue,
every wait, every tracked wildcard, every lookup and any owed refusal stayed. -/
structure ColdWildcardResolvingIngress (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (history : ColdWildcardResolvingHistory)
    (tagged : List (Usize × Udp.Host.PendingSend)) (before after : Socks)
    (events : List RetainedUdpEvent) (pulls : List UdpPullHistoryItem) : Prop where
  /-- Row by row, the same native send queue and the same native `wait_v6`. -/
  queues : SameSendQueues udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp.rows after.udp.udp.rows
  owed : after.udp.udp.send_error = before.udp.udp.send_error ∧
    after.udp.udp.send_error_at = before.udp.udp.send_error_at
  entries : UdpEntriesNoted udp before.udp after.udp (udpHistoryNotes pulls)
  at_ : (history.next ⟨events, pulls, []⟩ history.base.tracked history.base.refusal history.lookups []).AtQueued
    udp c₀ facts₀ n after tagged

/-- What `socketUpper.failed_v6` for `token` did from `before` to `after`.
`failed` are the rows whose first entry was refused, in order. -/
structure ColdWildcardResolvingLookupRefused (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (now token : U64)
    (history : ColdWildcardResolvingHistory) (tagged : List (Usize × Udp.Host.PendingSend))
    (before after : Socks) (failed : List Usize) (reports : List Ab) : Prop where
  /-- The rows that wait for `token`, and the rows whose lookup had failed while
  another report was owed. -/
  rows : UdpRowsWhere udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp.rows n (udpLookupLost token) failed
  /-- With no report owed before, every row in `failed` waits for `token`. -/
  matching : before.udp.udp.send_error = none → UdpRowsWhere udp.fictionet_layer_udpmemoryMemoryInst
    before.udp.udp.rows n (· = .Resolving token) failed
  reportsEq : reports = before.udp.udp.send_error.toList.map (udpRefusalReport before.udp.udp.send_error_at) ++
    failed.map fun i => udpRefusalReport i .AddressUnreachable6
  pulled : ∃ marked,
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp now token = ok marked ∧
    UdpSendErrorDrainReports udp.fictionet_layer_udpmemoryMemoryInst now marked after.udp.udp reports ∧
    /- The set may have changed when UDP owed a refusal. -/
    after.arrived_changed = (before.arrived_changed || marked.send_error.isSome)
  native : UdpFailedHeadsGone udp.fictionet_layer_udpmemoryMemoryInst token before.udp.udp after.udp.udp failed
  entries : ∀ sizes, UdpEntriesNoted udp before.udp after.udp (udpReportNotes sizes reports)
  /-- A wildcard first on a failed row waited for `token`, or its lookup had failed. -/
  wildcards : ∀ i ∈ failed, coldWildcardAt history.base.tracked i 0 = true →
    history.lookups i = .resolving token ∨ ∃ hop, history.lookups i = .failed hop
  /-- Any other refused packet was first on its row and waited for `token`, or
  its lookup had failed. -/
  ordinary : ∀ i ∈ failed, coldWildcardAt history.base.tracked i 0 = false → ∃ packet,
    pendingAtRow i tagged = packet ::
      pendingAtRow i (coldWildcardOrdinaryLeft history.base.tracked failed tagged) ∧
    (packet.resolution = .waiting token.val ∨ ∃ old, packet.resolution = .failed old)
  /-- The ordinary packets of every other row, with what they wait for. -/
  ordinaryKept : ∀ i, (i ∉ failed ∨ coldWildcardAt history.base.tracked i 0 = true) →
    pendingAtRow i (coldWildcardOrdinaryLeft history.base.tracked failed tagged) = pendingAtRow i tagged
  /-- A failed row waits for nothing. Every other lookup stays. -/
  lookups : ∀ i, ((history.lookups i).fail token).drained = if i ∈ failed then .none else history.lookups i
  at_ : (history.afterFailedLookup token before.udp.udp.send_error_at before.udp.udp.send_error failed).AtQueued
    udp c₀ facts₀ n after (coldWildcardOrdinaryLeft history.base.tracked failed tagged)

/-- The native lower-link notice loop, step by step: the Link and IP states, the
sockets with their history and ordinary packets, and the reports the failed
lookups pulled, in order. Each `token` is the one IP returned for that notice. -/
inductive ColdWildcardResolvingNotices (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (now : U64) :
    DrainLink → DrainIp R MB → ColdWildcardResolvingHistory → List (Usize × Udp.Host.PendingSend) → Socks →
    DrainLink → DrainIp R MB → ColdWildcardResolvingHistory → List (Usize × Udp.Host.PendingSend) → Socks →
    List Ab → Prop
  /-- Link has nothing more to hand up. -/
  | stop {link link' : DrainLink} {ip : DrainIp R MB} {history : ColdWildcardResolvingHistory}
      {tagged : List (Usize × Udp.Host.PendingSend)} {set : Socks}
      (pull : linkPull link now = ok (.Nothing, link')) (at_ : history.AtQueued udp c₀ facts₀ n set tagged) :
      ColdWildcardResolvingNotices tcp udp c₀ facts₀ n now link ip history tagged set
        link' ip history tagged set []
  /-- Link took a step, and UDP may try its queues again. -/
  | taken {link next link' : DrainLink} {ip ip' : DrainIp R MB} {history history' : ColdWildcardResolvingHistory}
      {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {before after last : Socks} {reports : List Ab}
      (pull : linkPull link now = ok (.Taken, next))
      (unblocked : (socketUpper tcp udp).unblocked before = ok after)
      (same_ : ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged before after [] [])
      (rest : ColdWildcardResolvingNotices tcp udp c₀ facts₀ n now next ip history tagged after
        link' ip' history' tagged' last reports) :
      ColdWildcardResolvingNotices tcp udp c₀ facts₀ n now link ip history tagged before
        link' ip' history' tagged' last reports
  /-- A notice that failed no lookup a transport waits for. -/
  | notice {link next link' : DrainLink} {ip told asked ip' : DrainIp R MB}
      {history history' : ColdWildcardResolvingHistory}
      {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {before after last : Socks} {reports : List Ab}
      {packet : fictionet_interface_packets.ToIp (Slice U8)}
      (pull : linkPull link now = ok (.Up packet, next))
      (done : deliver_link_up_notice ip now packet = ok (true, told))
      (none_ : takeResolutionFailure told = ok (none, asked))
      (unblocked : (socketUpper tcp udp).unblocked before = ok after)
      (same_ : ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged before after [] [])
      (rest : ColdWildcardResolvingNotices tcp udp c₀ facts₀ n now next asked history tagged after
        link' ip' history' tagged' last reports) :
      ColdWildcardResolvingNotices tcp udp c₀ facts₀ n now link ip history tagged before
        link' ip' history' tagged' last reports
  /-- A notice with which IP gave up the lookup `token`. -/
  | failed {link next link' : DrainLink} {ip told asked ip' : DrainIp R MB}
      {history history' : ColdWildcardResolvingHistory}
      {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {before refused after last : Socks}
      {packet : fictionet_interface_packets.ToIp (Slice U8)} {token : U64} {failed : List Usize}
      {reports later : List Ab}
      (pull : linkPull link now = ok (.Up packet, next))
      (done : deliver_link_up_notice ip now packet = ok (true, told))
      (gaveUp : takeResolutionFailure told = ok (some token, asked))
      (native : (socketUpper tcp udp).failed_v6 before now token = ok refused)
      (refusals : ColdWildcardResolvingLookupRefused udp c₀ facts₀ n now token history tagged before refused
        failed reports)
      (unblocked : (socketUpper tcp udp).unblocked refused = ok after)
      (same_ : ColdWildcardResolvingIngress udp c₀ facts₀ n
        (history.afterFailedLookup token before.udp.udp.send_error_at before.udp.udp.send_error failed)
        (coldWildcardOrdinaryLeft history.base.tracked failed tagged) refused after [] [])
      (rest : ColdWildcardResolvingNotices tcp udp c₀ facts₀ n now next asked
        (history.afterFailedLookup token before.udp.udp.send_error_at before.udp.udp.send_error failed)
        (coldWildcardOrdinaryLeft history.base.tracked failed tagged) after
        link' ip' history' tagged' last later) :
      ColdWildcardResolvingNotices tcp udp c₀ facts₀ n now link ip history tagged before
        link' ip' history' tagged' last (reports ++ later)

/-- The notice part of the native pull after the received frames: the loop runs
when Link owes a record or its deadline has come. -/
inductive ColdWildcardResolvingNoticePhase (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (start : Stack R MB)
    (history : ColdWildcardResolvingHistory) (tagged : List (Usize × Udp.Host.PendingSend)) (before : Socks) :
    Stack R MB → ColdWildcardResolvingHistory → List (Usize × Udp.Host.PendingSend) → Socks → List Ab → Prop
  | quiet (idle : (start.link.owed_up_len > 0#usize || start.last_now ≥ start.link_due) = false)
      (at_ : history.AtQueued udp c₀ facts₀ n before tagged) :
      ColdWildcardResolvingNoticePhase tcp udp c₀ facts₀ n start history tagged before
        start history tagged before []
  | drained {final : Stack R MB} {link : DrainLink} {ip : DrainIp R MB}
      {history' : ColdWildcardResolvingHistory} {tagged' : List (Usize × Udp.Host.PendingSend)} {after : Socks}
      {reports : List Ab}
      (steps : ColdWildcardResolvingNotices tcp udp c₀ facts₀ n start.last_now start.link start.ip history tagged
        before link ip history' tagged' after reports)
      (settled : Stack.sync_link_due { start with link := link, ip := ip } = ok final) :
      ColdWildcardResolvingNoticePhase tcp udp c₀ facts₀ n start history tagged before
        final history' tagged' after reports

end StackGlue.Poll
