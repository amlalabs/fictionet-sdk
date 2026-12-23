import StackProofs.Top.Glue.PollPublicIngressSingleLower
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressNotice
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSync
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTransports
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop

/-! # `poll_ingress_single` from sockets whose cold wildcards wait for lookups

The socket history is `ColdWildcardResolvingHistory`. A call that syncs, pulls or
drains notices can refuse packets, also when the device then has no frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The receipt of one call at the sockets. Only these six take them. -/
inductive IngressSingleResolvingDid (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) :
    IngressSingleCall → ColdWildcardResolvingHistory → State → ColdWildcardResolvingHistory → State → Prop
  /-- Both report lists of the sync, with the packets that left. -/
  | sync {history final : ColdWildcardResolvingHistory} {a b : State} {pre post : List ColdWildcardManyDrop}
      {esPre esPost : List RetainedUdpEvent} {oldAddrs : UdpEffect.AddressLists}
      (synced : ColdWildcardResolvingSynced tcp udp a.ifaceState a.sockets b.sockets c₀ facts₀ n history pre post
        esPre esPost oldAddrs)
      (after : final = history.next
        ⟨esPre ++ [.configured (.configure
            { s4 := a.sockets.udp.udp.source4, s6 := a.sockets.udp.udp.source6, addrs := oldAddrs
              z4 := a.ifaceState.stack.sizes.1, z6 := a.ifaceState.stack.sizes.2 })] ++
          esPost ++ [.refresh (udpSyncLive a.ifaceState.stack)],
          pullHistoryOfReports (coldWildcardOrdinaryReports
            (coldWildcardOwed a.sockets.udp.udp history.base.refusal ++ coldWildcardDropReports (pre ++ post))),
          coldWildcardResolvingSyncEvents (udpSyncLive a.ifaceState.stack) a.sockets.udp.udp history.base.refusal
            pre post history.base.tracked⟩
        (coldWildcardSynced (udpSyncLive a.ifaceState.stack) (pre ++ post) history.base.tracked) none
        (history.lookups.left (coldWildcardGone (pre ++ post)))
        (coldWildcardFailedLog history.lookups pre)) :
      IngressSingleResolvingDid tcp udp c₀ facts₀ n .sync history a final b
  /-- The TCP table's clock is the stack's, and the rest of the set is as it was. -/
  | clock {history : ColdWildcardResolvingHistory} {a b : State} {timestamp eff : time.Instant}
      (same_ : b.sockets = clockedSockets a.sockets b.ifaceState.stack.last_now) :
      IngressSingleResolvingDid tcp udp c₀ facts₀ n (.clock timestamp eff) history a history b
  | mark {history : ColdWildcardResolvingHistory} {a b : State} {active : Bool}
      (same_ : b.sockets.udp = a.sockets.udp) :
      IngressSingleResolvingDid tcp udp c₀ facts₀ n (.mark active) history a history b
  /-- Every Link notice, and the reports of the lookups Link gave up. -/
  | notices {history final : ColdWildcardResolvingHistory} {a b : State}
      {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {reports : List Ab}
      (phase : ColdWildcardResolvingNoticePhase tcp udp c₀ facts₀ n a.ifaceState.stack history tagged a.sockets
        b.ifaceState.stack final tagged' b.sockets reports)
      (entries : UdpEntriesNoted udp a.sockets.udp b.sockets.udp (udpReportNotes reports)) :
      IngressSingleResolvingDid tcp udp c₀ facts₀ n .notices history a final b
  /-- TCP's reports, then UDP's if it was asked. -/
  | transports {history final : ColdWildcardResolvingHistory} {a b : State}
      {tcpReads : List (TcpNotice × sockets.tcp.TcpSockets TM TE B G C O)}
      {middle : sockets.tcp.TcpSockets TM TE B G C O} {reports : List TransportReport}
      (reads : TcpPullReportReads tcp a.ifaceState.stack.last_now a.sockets.tcp tcpReads middle)
      (drained : middle.host.reports_owed = false)
      (calls : TransportPullCalls tcp udp a.ifaceState.stack.last_now a.sockets tcpReads middle b.sockets.udp_quiet
        b.sockets)
      (free : b.sockets.udp.udp.send_error = none)
      (answers : (b.sockets.udp_quiet = true ∧ b.sockets.udp = a.sockets.udp ∧ final = history ∧
          history.base.refusal = none ∧ reports = transportReports (tcpReads.map (·.1)) []) ∨
        (b.sockets.udp_quiet = false ∧ ∃ reads last,
          ColdWildcardPullAllDone udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n a.ifaceState.stack.last_now
            history final a.sockets.udp.udp b.sockets.udp.udp reads last ∧
          reports = transportReports (tcpReads.map (·.1)) (udpPullReports (reads.map (·.answer))))) :
      IngressSingleResolvingDid tcp udp c₀ facts₀ n .transports history a final b
  /-- The frame changed no send queue, no lookup and no wildcard. -/
  | deliver {history final : ColdWildcardResolvingHistory} {a b : State} {frame : Slice U8}
      {tagged : List (Usize × Udp.Host.PendingSend)} {events : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
      (ingress : ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged
        a.sockets b.sockets events pulls)
      (after : final =
        history.next ⟨events, pulls, []⟩ history.base.tracked history.base.refusal history.lookups []) :
      IngressSingleResolvingDid tcp udp c₀ facts₀ n (.deliver frame) history a final b
  | finish {history : ColdWildcardResolvingHistory} {a b : State} {changed : Bool}
      (same_ : b.sockets.udp = a.sockets.udp) :
      IngressSingleResolvingDid tcp udp c₀ facts₀ n (.finish changed) history a history b

variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : StartSix} {ctor : Whole.State → Prop}

/-- The sweep at the end of a call writes TCP only. -/
private theorem finish_poll_udp {before after : Socks} {now : U64} {changed : Bool}
    (run : sockets.upper.SocketSet.finish_poll tcp udp before now = ok (changed, after)) :
    after.udp = before.udp := by
  unfold sockets.upper.SocketSet.finish_poll at run
  exact coldWildcard_finish_egress_poll_udp (before := { before with tcp := { before.tcp with now } }) run

theorem ingress_single_resolving_socket_laws
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp) (layerFacts : LayerFactsOf c₀ facts₀)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val) :
    IngressSingleSocketLaws driver tcp udp pack laws ipCfg e4 g4 g6 six ctor
      (fun (history : ColdWildcardResolvingHistory) (set : Socks) => history.At udp c₀ facts₀ n set)
      (IngressSingleResolvingDid tcp udp c₀ facts₀ n) := by
  intro call log history a b takes ran live at_
  cases ran with
  | configure | addresses | receive | acquiring | release => cases takes
  | clock =>
    exact ⟨history, .clock rfl, by unfold ColdWildcardResolvingHistory.At at at_ ⊢; exact at_⟩
  | sync run =>
    obtain ⟨pre, post, esPre, esPost, oldAddrs, synced⟩ :=
      coldWildcardResolving_sync_sockets_slow storage addresses layerFacts.send_facts live.sources at_ run
    exact ⟨_, .sync synced rfl, synced.at_⟩
  | mark run =>
    have same_ := refresh_ipv4_bootstrap_udp_frame run
    exact ⟨history, .mark same_, by
      unfold ColdWildcardResolvingHistory.At at at_ ⊢; dsimp only; rw [same_]; exact at_⟩
  | notices due run =>
    obtain ⟨tagged, queued⟩ := ColdWildcardResolvingHistory.at_iff_queued.mp at_
    obtain ⟨_, _, final, tagged', reports, steps, settled⟩ :=
      coldWildcardResolving_drain_link_up_steps tcp udp storage entries queued run
    exact ⟨final, .notices (.drained steps settled) (steps.entries entries),
      ColdWildcardResolvingHistory.at_iff_queued.mpr ⟨tagged', steps.at_⟩⟩
  | transports run =>
    obtain ⟨_, _, final, _, reads, drained, calls, reached, free, answers⟩ :=
      coldWildcardResolving_pull_transports_of_run storage layerFacts.send_facts run at_
    exact ⟨final, .transports reads drained calls free answers, reached⟩
  | deliver run =>
    obtain ⟨tagged, queued⟩ := ColdWildcardResolvingHistory.at_iff_queued.mp at_
    obtain ⟨_, aligned, atClock, _⟩ := live.lower.deliver_at_clock run
    obtain ⟨_, _, _, _, _, _, _, ingress⟩ := coldWildcardResolving_deliver_configured_frame tcp udp
      (before := a.sockets) (tagged := tagged) storage entries
      layerFacts pack hands ipMtu aligned.link aligned.ip aligned.clock queued atClock
    exact ⟨_, .deliver ingress rfl, ColdWildcardResolvingHistory.at_iff_queued.mpr ⟨tagged, ingress.at_⟩⟩
  | finish run =>
    have same_ := finish_poll_udp run
    exact ⟨history, .finish same_, by
      unfold ColdWildcardResolvingHistory.At at at_ ⊢; dsimp only; rw [same_]; exact at_⟩

private theorem notices_log {now : U64} {link link' : DrainLink} {ip ip' : DrainIp R MB}
    {history history' : ColdWildcardResolvingHistory} {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
    {before after : Socks} {reports : List Ab}
    (steps : ColdWildcardResolvingNotices tcp udp c₀ facts₀ n now link ip history tagged before link' ip' history'
      tagged' after reports) : ∃ added, history'.log = history.log ++ added := by
  induction steps with
  | stop => exact ⟨[], (List.append_nil _).symm⟩
  | taken _ _ _ _ next => exact next
  | notice _ _ _ _ _ _ next => exact next
  | failed _ _ _ _ _ _ _ _ next =>
    obtain ⟨_, next⟩ := next
    exact ⟨_, next.trans (List.append_assoc ..)⟩

private theorem notice_phase_log {start final : Stack R MB} {history history' : ColdWildcardResolvingHistory}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {before after : Socks} {reports : List Ab}
    (phase : ColdWildcardResolvingNoticePhase tcp udp c₀ facts₀ n start history tagged before final history' tagged'
      after reports) : ∃ added, history'.log = history.log ++ added := by
  cases phase with
  | quiet => exact ⟨[], (List.append_nil _).symm⟩
  | drained steps => exact notices_log steps

/-- The lookup log only grows. -/
private theorem IngressSingleResolvingDid.log {call : IngressSingleCall} {history final : ColdWildcardResolvingHistory}
    {a b : State} (did : IngressSingleResolvingDid tcp udp c₀ facts₀ n call history a final b) :
    ∃ added, final.log = history.log ++ added := by
  have same_ : ∃ added, history.log = history.log ++ added := ⟨[], (List.append_nil _).symm⟩
  cases did with
  | sync _ after => exact ⟨_, by rw [after]; rfl⟩
  | clock | mark | finish => exact same_
  | deliver _ after => exact ⟨_, by rw [after]; rfl⟩
  | notices phase =>
    exact notice_phase_log phase
  | transports _ _ _ _ answers =>
    rcases answers with ⟨_, _, rfl, _⟩ | ⟨_, _, _, done, _⟩
    · exact same_
    · obtain ⟨_, _, _, _, _, totals⟩ := done.trace
      exact ⟨_, totals.log⟩

/-- After a sync no SEND error is owed. -/
private theorem ColdWildcardResolvingSynced.free {s : iface.InterfaceOf R MB} {before after : Socks}
    {history : ColdWildcardResolvingHistory} {pre post : List ColdWildcardManyDrop} {esPre esPost oldAddrs}
    (synced : ColdWildcardResolvingSynced tcp udp s before after c₀ facts₀ n history pre post esPre esPost oldAddrs) :
    after.udp.udp.send_error = none := by
  obtain ⟨_, _, _, uDrained, uChecked, _, _, _, receipt, _, _, _, _, _, checked, unblocked⟩ := synced.stages
  rw [unblocked.fields, checked.fields]
  exact receipt.steps.postDrainEmpty

private theorem IngressSingleResolvingDid.free {call : IngressSingleCall}
    {history final : ColdWildcardResolvingHistory} {a b : State}
    (did : IngressSingleResolvingDid tcp udp c₀ facts₀ n call history a final b)
    (quiet : call ≠ .notices ∧ ∀ frame, call ≠ .deliver frame)
    (before : call = .transports ∨ a.sockets.udp.udp.send_error = none) : b.sockets.udp.udp.send_error = none := by
  cases did with
  | sync synced => exact synced.free
  | clock same_ | mark same_ | finish same_ => rw [same_]; exact before.resolve_left nofun
  | notices => exact (quiet.1 rfl).elim
  | transports _ _ _ free => exact free
  | deliver => exact (quiet.2 _ rfl).elim

section Receipts

variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}

local notation "Receipt" => IngressSingleReceipt driver tcp udp
  (IngressSingleLive pack laws ipCfg e4 g4 g6 six ctor fun history set =>
    ColdWildcardResolvingHistory.At history udp c₀ facts₀ n set)
  (IngressSingleDid tcp udp (IngressSingleResolvingDid tcp udp c₀ facts₀ n))

private theorem ingress_receipt_log {h h' : IngressLowerLog E × ColdWildcardResolvingHistory} {a b : State}
    {calls : List IngressSingleCall} (receipt : Receipt h a calls h' b) : ∃ added, h'.2.log = h.2.log ++ added := by
  induction receipt with
  | done => exact ⟨[], (List.append_nil _).symm⟩
  | call _ _ did _ next =>
    obtain ⟨later, next⟩ := next
    have one := did.sockets
    split at one
    · obtain ⟨added, one⟩ := one.log
      exact ⟨added ++ later, by rw [next, one, List.append_assoc]⟩
    · exact ⟨later, by rw [next, one.1]⟩

/-- A transport pull leaves no SEND error owed. Only a Link notice or a frame could owe one after it. -/
private theorem ingress_receipt_free {h h' : IngressLowerLog E × ColdWildcardResolvingHistory} {a b : State}
    {calls : List IngressSingleCall} (receipt : Receipt h a calls h' b)
    (quiet : ∀ call ∈ calls, call ≠ .notices ∧ ∀ frame, call ≠ .deliver frame)
    (free : a.sockets.udp.udp.send_error = none) : b.sockets.udp.udp.send_error = none := by
  induction receipt with
  | done => exact free
  | @call _ _ _ _ _ _ call _ _ _ did _ next =>
    refine next (fun _ found => quiet _ (List.mem_cons_of_mem _ found)) ?_
    have kept := quiet call List.mem_cons_self
    have one := did.sockets
    split at one
    · exact one.free kept (.inr free)
    · rw [one.2]; exact free

private theorem ingress_receipt_settled {h h' : IngressLowerLog E × ColdWildcardResolvingHistory} {a b : State}
    {calls : List IngressSingleCall} (receipt : Receipt h a calls h' b) (settled : IngressSettled calls) :
    b.sockets.udp.udp.send_error = none := by
  obtain ⟨before, after, rfl, quiet⟩ := settled
  obtain ⟨_, _, _, rest⟩ := receipt.split
  cases rest with
  | call _ _ did rest =>
    refine ingress_receipt_free rest quiet ?_
    exact IngressSingleResolvingDid.free did.sockets (by simp) (.inl rfl)

end Receipts

/-- One native public `poll_ingress_single` from any reached lookups. The state
`ready`, with everything the calls before the device did, is reached whether or
not the device had a frame. `configured` is asked only of the `routes_due` this
call entered. -/
theorem public_resolving_ingress_single
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp) (layerFacts : LayerFactsOf c₀ facts₀)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {start out : State} {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    {log : IngressLowerLog E} {history : ColdWildcardResolvingHistory}
    (lower : IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log start.ifaceState.stack)
    (initial : history.At udp c₀ facts₀ n start.sockets)
    (configured : ∀ {eff : time.Instant} {timed cfg : iface.InterfaceOf R MB} {log : IngressLowerLog E},
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) → timed.changed = true →
      iface.InterfaceOf.routes_due timed = ok cfg → IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log timed.stack →
      ∃ log' linkCrossed ipCrossed, IngressLowerGained [] log log' linkCrossed ipCrossed ∧
        IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log' cfg.stack)
    (run : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) :
    ∃ eff timed cfg acquiring active ready frame entry rest,
    ∃ (first last : IngressLowerLog E × ColdWildcardResolvingHistory), ∃ linkCrossed ipCrossed,
      IngressSingleRun driver tcp udp timestamp start eff timed cfg acquiring active ready frame answer out ∧
      IngressEntryShape acquiring active entry ∧ IngressReceiveShape eff acquiring active frame rest ∧
      IngressSingleReceipt driver tcp udp
        (IngressSingleLive pack laws ipCfg e4 g4 g6 six ctor fun history set => history.At udp c₀ facts₀ n set)
        (IngressSingleDid tcp udp (IngressSingleResolvingDid tcp udp c₀ facts₀ n)) (log, history) start
        (.clock timestamp eff :: (if timed.changed then [.configure] else []) ++ entry) first ready ∧
      IngressSingleReceipt driver tcp udp
        (IngressSingleLive pack laws ipCfg e4 g4 g6 six ctor fun history set => history.At udp c₀ facts₀ n set)
        (IngressSingleDid tcp udp (IngressSingleResolvingDid tcp udp c₀ facts₀ n)) first ready rest last out ∧
      IngressLowerGained frame.toList log last.1 linkCrossed ipCrossed ∧
      IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor last.1 out.ifaceState.stack ∧
      last.2.At udp c₀ facts₀ n out.sockets ∧ (∃ lookupAdded, last.2.log = history.log ++ lookupAdded) ∧
      ready.sockets.udp.udp.send_error = none ∧ out.sockets.udp.udp.send_error = none := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, entry, rest, first, last, run, shape, tail, before,
      after⟩ :=
    ingress_single_reached (ingress_single_laws hands ipMtu
      (ingress_single_resolving_socket_laws storage entries addresses layerFacts pack laws hands ipMtu))
      (h := (log, history)) ⟨lower, initial⟩
      (by
        rintro eff timed cfg ⟨log, history⟩ advance marked routes ⟨lower, at_⟩
        obtain ⟨log', linkCrossed, ipCrossed, gained, lower'⟩ := configured advance marked routes lower
        exact ⟨(log', history), ⟨⟨_, _, gained, nofun⟩, rfl, rfl⟩, lower', at_⟩) run
  have whole := before.append after
  obtain ⟨linkCrossed, ipCrossed, gained⟩ := whole.gained
  have free := ingress_receipt_settled before (shape.settled.after _)
  refine ⟨eff, timed, cfg, acquiring, active, ready, frame, entry, rest, first, last, linkCrossed, ipCrossed, run,
    shape, tail, before, after, ?_, after.ends.2.1.1, after.ends.2.1.2, ingress_receipt_log whole, free, ?_⟩
  · have frames : (IngressSingleCall.clock timestamp eff ::
        (if timed.changed then [IngressSingleCall.configure] else []) ++ entry ++ rest).flatMap
        IngressSingleCall.delivered = frame.toList := by
      rw [List.flatMap_append, List.flatMap_append, shape.delivered, tail.delivered]
      cases timed.changed <;> rfl
    rwa [frames] at gained
  · cases frame with
    | none =>
      rw [(run.receive.none_iff.2 rfl).1]
      exact free
    | some _ => exact ingress_receipt_settled after tail.settled

#print axioms ingress_single_resolving_socket_laws
#print axioms public_resolving_ingress_single

end StackGlue.Poll
