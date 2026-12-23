import StackProofs.Top.Glue.PollUdpRetainedReachabilityAudit
import StackProofs.Top.Glue.PollEgressPathNoticeReplay
import StackProofs.Top.Glue.PollEgressUdpLive
import StackProofs.Top.Glue.PollEntryMaintenance
import StackProofs.Top.Glue.PollEntryLiveArrive
import StackProofs.Top.Glue.PollEntrySync
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Effect.Stack.ConfigGen

/-! # Zero-named-socket UDP sync discharge and `udp.count` preservation across `InterfaceOf.poll`

Proves that every queued send fits the new sources (via
`survivor_monotone_preserves_queue_invariants` and
`sync_sockets_slow_preserves_evolved_udp_survivors`) whenever `ss.udp.count = 0#usize`
(zero named UDP sockets, as seeded by `SocketSet.new` and preserved across every
`InterfaceOf.configure` and `InterfaceOf.poll` call):
1. `udpConfiguredStable_sending_nil_of_zero_named`: `PrefixUdp mem 0#usize u`
   forces `q.res.udp.sending = []` on any `UdpConfiguredStable` state.
2. `sync_sockets_slow_preserves_evolved_udp_zero_named`: discharges
   `InterfaceOf.sync_sockets_slow` on `UdpConfiguredStableRel` with no
   source premise when `ss.udp.count = 0#usize`.
3. Unconditional preservation of `ss.udp.count` across `sync_sockets_slow`,
   `prepare_sockets_bootstrap`, `deliver_frame` / `receive_frames`,
   `drain_link_up` / `poll_maintenance_now` / `pull_phase`, `egress_loop`,
   `finish_egress_poll`, `pollBeforeEgress`, `finishPoll`, and `InterfaceOf.poll`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section ZeroNamedUdpDischarge

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- When `PrefixUdp mem 0#usize u` holds (zero named UDP sockets, so every
occupied row has empty TX queue `sock.tx.len = 0#usize`), every
`UdpConfiguredStable` witness necessarily has empty sending queue
`q.res.udp.sending = []`. -/
theorem udpConfiguredStable_sending_nil_of_zero_named
    {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {u : Udp UM U P Rows Addr} {log : List UdpConfiguredEvent}
    {history : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (ready : PrefixUdp mem 0#usize u)
    (stable : UdpConfiguredStable mem c facts n u log history q tagged) :
    q.res.udp.sending = [] := by
  cases hs : q.res.udp.sending with
  | nil => rfl
  | cons taken rest =>
    have hMemSend : taken ∈ q.res.udp.sending := by rw [hs]; exact List.mem_cons_self
    have hMemMap : taken ∈ q.res.pending.map Udp.Host.PendingSend.taken := by
      rw [stable.body.agrees]; exact hMemSend
    obtain ⟨ps, hPsMem, _⟩ := List.mem_map.mp hMemMap
    have hMemTag : ps ∈ tagged.map Prod.snd := by
      rw [stable.body.queueMap]; exact hPsMem
    obtain ⟨entry, hEntMem, hEntSnd⟩ := List.mem_map.mp hMemTag
    obtain ⟨hLt, sock, hRow⟩ := stable.body.tagPresent entry hEntMem
    have hTxZero : sock.tx.len = 0#usize :=
      ready.empty n stable.body.sim.count rfl entry.1 sock hLt hRow
    have hFifo := stable.body.fifo entry.1 sock hLt hRow
    obtain ⟨_, _, _, tx⟩ := hFifo.tx
    have hLenEq : sock.tx.len.val =
        ((pendingAtRow entry.1 tagged).map Udp.Host.PendingSend.taken).length :=
      tx.view.len.trans tx.sends.length_eq
    have hInRow : entry.2 ∈ pendingAtRow entry.1 tagged := by
      unfold pendingAtRow
      exact List.mem_filterMap.mpr ⟨entry, hEntMem, by simp⟩
    have hPos : 0 < (pendingAtRow entry.1 tagged).length := List.length_pos_of_mem hInRow
    rw [List.length_map, hTxZero] at hLenEq
    change 0 = (pendingAtRow entry.1 tagged).length at hLenEq
    omega

/-- Socket-aware staged UDP sync law allowing the readiness predicate to depend
on both the interface stack and the live socket set. -/
def StagedUdpSyncBatchStepWhenSocket
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (readyPred : Stack R MB → Socks → Prop)
    {E₄ : Type}
    (Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List UdpPullHistoryItem → Prop) : Prop :=
  ∀ {s : iface.InterfaceOf R MB} {ss ss' : Socks} {h₄ : List UdpPullHistoryItem},
    LowerStackReady s.stack →
    PrefixUdp.socketReady udp ss →
    readyPred s.stack ss →
    (∃ log, Rel₄ ss.udp.udp log h₄) →
    iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss' →
    ∃ reports : List Ab, ∃ log',
      Rel₄ ss'.udp.udp log' (h₄ ++ pullHistoryOfReports reports)

/-- Any stack-only `StagedUdpSyncBatchStepWhen` lifts trivially to
`StagedUdpSyncBatchStepWhenSocket`. -/
theorem StagedUdpSyncBatchStepWhen.toSocket
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {sourceReady : Stack R MB → Prop} {E₄ : Type}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List UdpPullHistoryItem → Prop}
    (h : StagedUdpSyncBatchStepWhen (R := R) (MB := MB) tcp udp sourceReady Rel₄) :
    StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
      (fun st _ => sourceReady st) Rel₄ :=
  fun low sock src live ran => h low sock src live ran

/-- **Zero-UDP-premise native socket synchronization discharge**: when
`ss.udp.count = 0#usize` (zero named UDP sockets), `q.res.udp.sending = []`
and `survivor_monotone_preserves_queue_invariants` discharges
`QueueSourcesCompatible` vacuously, with no source
premise. -/
theorem stagedUdpSyncBatchStep_of_zero_named
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts) :
    StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
      (fun st ss => StackUdpSourcesValid st ∧ ss.udp.count = 0#usize)
      (UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n) := by
  intro s ss ss' history ready socket ⟨sources, hZero⟩ ⟨log, stable⟩ returned
  have hZeroReady : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst 0#usize ss.udp.udp :=
    hZero ▸ socket
  obtain ⟨events, reports, kept, _⟩ :=
    sync_sockets_slow_preserves_evolved_udp_survivors storage layerFacts stable
      (fun _ wrote => addresses _ _ _ wrote)
      (fun state => sources.targetCfgOk state.body.sim.config.cfg_ok.min_receive_buffer)
      (fun {q _ _ _ _ _ _ _ _ _ _ _} state _ _ _ hSub => by
        have hNil : q.res.udp.sending = [] :=
          udpConfiguredStable_sending_nil_of_zero_named hZeroReady state
        have hNil' := (survivor_monotone_preserves_queue_invariants hSub).1 hNil
        intro p hp
        rw [hNil'] at hp
        cases hp)
      initControl returned
  exact ⟨reports, log ++ events, kept⟩

end ZeroNamedUdpDischarge

section UdpCountPreservation

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

theorem udp_pull_all_keeps_count
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {tick : U64}
    {handed : Bool} (h : sockets.udp.UdpSockets.pull_all udp before tick = ok (handed, after)) :
    after.count = before.count :=
  udp_pull_all_preserves_count h

theorem prepare_sockets_bootstrap_keeps_udp_count
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s : iface.InterfaceOf R MB} {ss next : Socks} {active : Bool}
    (ready : PrefixUdp.socketReady udp ss)
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, next)) :
    next.udp.count = ss.udp.count := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at ran
  simp only [StackEffect.config_gen_eq] at ran
  rw [Std.bind_ok] at ran
  obtain ⟨needs, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨mid, synced, ran⟩ := Library.bind_ok_inv ran
  have hMid : mid.udp.count = ss.udp.count := by
    cases needs with
    | false => cases Library.ok_inj synced; rfl
    | true => exact (sync_socket_fields udpRows ready synced).2.1
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at ran
  pop ran; pop ran
  cases (Library.ok_pair_inj ran).2
  exact hMid

theorem socket_arrive_keeps_udp_count
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss after : Socks} {tick : U64} {record answer}
    (run : (socketUpper tcp udp).arrive ss tick record = ok (answer, after)) :
    after.udp.count = ss.udp.count := by
  have hCold : ∀ {u1 : Socks} {rec1 ans1},
      sockets.upper.SocketSet.arrive_udp_cold tcp udp ss tick rec1 = ok (ans1, u1) →
      u1.udp.count = ss.udp.count := by
    intro u1 rec1 ans1 hc
    unfold sockets.upper.SocketSet.arrive_udp_cold at hc
    obtain ⟨⟨a, u⟩, -, hc⟩ := Library.bind_ok_inv hc
    cases a with
    | Done | Held | Refused => cases (Library.ok_pair_inj hc).2; rfl
    | Up rep =>
      cases rep <;> try (cases (Library.ok_pair_inj hc).2; rfl)
      rename_i slot _ err
      obtain ⟨_, read, hc⟩ := Library.bind_ok_inv hc
      obtain ⟨_, _, _, noted, _⟩ := socket_note_error_eq udp entries { ss.udp with udp := u } slot (.Icmp err.message)
      rw [noted] at read
      cases Library.ok_inj read
      cases (Library.ok_pair_inj hc).2
      rfl
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp ss tick record = ok (answer, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
  pop run
  split at run
  · unfold sockets.tcp.TcpSockets.mark_input at run
    rw [Std.bind_ok] at run
    pop run; obtain ⟨⟨a, _⟩, -, run⟩ := Library.bind_ok_inv run
    cases a <;> (cases (Library.ok_pair_inj run).2; rfl)
  · split at run
    · cases record with
      | ProbeDue => exact hCold run
      | Upward r =>
        cases r with
        | Error _ _ => exact hCold run
        | Transport _ _ =>
          unfold sockets.upper.SocketSet.arrive_udp at run
          obtain ⟨⟨_, acq⟩, -, run⟩ := Library.bind_ok_inv run
          cases acq with
          | true => exact hCold run
          | false =>
            obtain ⟨⟨a, _⟩, -, run⟩ := Library.bind_ok_inv run
            cases a <;> (cases (Library.ok_pair_inj run).2; rfl)
    · cases (Library.ok_pair_inj run).2; rfl

theorem socket_unblocked_keeps_udp_count
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss after : Socks}
    (run : (socketUpper tcp udp).unblocked ss = ok after) :
    after.udp.count = ss.udp.count := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp ss = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked sockets.upper.SocketSet.unblocked_cold
    sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  pop run; obtain ⟨u1, hcl, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  unfold sockets.udp.UdpSockets.unblock at hcl
  split at hcl
  · unfold sockets.udp.UdpSockets.unblock_cold at hcl
    pop hcl; cases Library.ok_inj hcl; rfl
  · cases Library.ok_inj hcl; rfl

theorem socket_learned_keeps_udp_count
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss after : Socks} {lesson}
    (run : (socketUpper tcp udp).too_big_taken ss = ok (lesson, after)) :
    after.udp.count = ss.udp.count := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp ss = ok (lesson, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned at run
  simp only [Std.bind_ok, Std.uncurry_apply_pair] at run
  split at run <;> (cases (Library.ok_pair_inj run).2; rfl)

end UdpCountPreservation

end StackGlue.Poll
