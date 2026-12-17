import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded
import StackProofs.Top.Glue.PollPublicWakeReads
import StackProofs.Top.Glue.PollPublicTcpReportReadsLive
import StackProofs.Top.Glue.PollPublicUdpSelectedBindSegments
import StackProofs.Top.Glue.PollUdpConfiguredCalls

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp fictionet_interface_datagrams_with_ports
open Machines Machines.Calls Machines.Storage UdpLayerTop UdpLayerSim UdpLayerRfc
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {headerGuard : Option (StackDriven.IpState R MB → Prop)}
variable {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr} {deviceMtu : U32}
variable {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts₀ c₀) UdpLayerTop.udpPullReading _root_.Udp.maxLength
      (UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n) al₄ ev₄ bundleInitial headerGuard}
variable {linkLaws : LinkStagedClockLaws R MB Rel₁}

/-- The selected row writeback appends one actual configured bind call, with
its selected handle and the native outcome, through either Link clock state. -/
theorem admitted_staged_outer_selected_udp_bind
    {stack : Stack R MB} {j : Layers} {slot : Usize} {req : BindRequest}
    {answer : BindOutcome} {u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    (storage : UdpStorageLaws Udp) (facts : LayerFactsOf c₀ facts₀)
    (st : AdmittedStagedOuter bundle linkLaws stack j)
    (free : Free UdpRows j.upper.second.rows slot)
    (run : Udp.bind_at Udp j.upper.second slot req = ok (answer, u')) :
    AdmittedStagedOuter bundle linkLaws stack
      { j with upper := { j.upper with second := u' } } := by
  let out : Slice U8 := Slice.from [] (by simp)
  let request : UdpPullCall := .inl (.Bind req, out)
  let result : UdpPullAnswer := .inl (some (.Bound answer (boundHandle slot answer)), out)
  have advance : ∀ {h}, (∃ log, UdpConfiguredStableRel Udp c₀ facts₀ n j.upper.second log h) →
      ∃ log', UdpConfiguredStableRel Udp c₀ facts₀ n u' log'
        (h ++ [.above (.call request), .up (.answer result)]) := by
    rintro h ⟨log, nativeCfg, tagged, current⟩
    have rows : RowsOk UdpRows :=
      ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨storage.rows.1, storage.rows.2.1⟩, storage.rows.2.2.1, storage.rows.2.2.2⟩
    obtain ⟨actual, next, cfg', events, readback, advanced, _⟩ :=
      current.bind_at (Lawful.of_chain storage.metas) rows facts free req out
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans readback)
    exact ⟨log ++ events, cfg', tagged, advanced⟩
  rcases st with ⟨_, chain⟩ | ⟨target, timeLe, _, chain⟩
  · exact Or.inl (chainInv_upper_second_call (q := request) (x := result) chain advance)
  · exact Or.inr ⟨target, timeLe,
      chainInv_upper_second_call (q := request) (x := result) chain advance⟩

variable {allowTcp : Bool}
local notation "ApiSelected" =>
  pollApiWithSelectedUdpBind Udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
local notation "PollLive" =>
  AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp (sockets.SocketSet.udp sk))

/-- An entered or refused typed bind rejoins the exact returned socket set
and advances the configured history only through the call the wrapper made. -/
theorem public_routedMixed_selected_bind_preserves_live
    {initial j : Layers} {before after : State} {ctrl : Control}
    {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.udp.BindError}
    (storage : UdpStorageLaws Udp) (facts : LayerFactsOf c₀ facts₀)
    (live : PollLiveStateByRows tcp udp ApiSelected PollLive initial
      before.ifaceState before.sockets ctrl j)
    (tag : handle.tag ≠ 0#u64)
    (run : sockets.udp_calls.UdpSockets.bind udp before.sockets.udp handle endpoint =
      ok (answer, after.sockets.udp))
    (tcpEq : after.sockets.tcp = before.sockets.tcp)
    (ifaceEq : after.ifaceState = before.ifaceState) :
    PollLiveStateByRows tcp udp ApiSelected PollLive initial
      after.ifaceState after.sockets ctrl
      { j with upper := { j.upper with second := after.sockets.udp.udp } } := by
  have udpEq : j.upper.second = before.sockets.udp.udp := by rw [live.related.2]; rfl
  obtain ⟨reached, receipt⟩ := public_udp_checked_bind_reaches
    (tick := before.ifaceState.stack.last_now) live.prior udpEq run
  obtain ⟨table, _, _, emptyNotice, _⟩ :=
    udpSockets_bind_preserves_tableInv storage.rows live.startLive.2.2.1 tag run
  have related : RelatedByRows TcpRows before.ifaceState after.sockets ctrl
      {j with upper := { j.upper with second := after.sockets.udp.udp }} := by
    refine ⟨by rw [tcpEq]; exact live.related.1, ?_⟩
    conv_lhs => rw [live.related.2]
    unfold withTcpRows joinedView
    rw [tcpEq]
  have outer : AdmittedStagedOuter bundle linkLaws before.ifaceState.stack
      {j with upper := { j.upper with second := after.sockets.udp.udp }} := by
    rcases receipt with ⟨_, unchanged⟩ | ⟨slot, outcome, _, _, admitted, actual⟩
    · rw [unchanged]
      exact live.startLive.2.2.2
    · let req : BindRequest := { address := endpoint.address, port := endpoint.port, remote := none }
      have free : Free UdpRows j.upper.second.rows slot := admitted
      change (do
        let (x, next) ← Udp.bind_at Udp j.upper.second slot req
        ok (Sum.inr x, {j with upper := { j.upper with second := next }})) =
        ok (.inr outcome, {j with upper := { j.upper with second := after.sockets.udp.udp }}) at actual
      obtain ⟨⟨result, udpOut⟩, ran, returned⟩ := Library.bind_ok_inv actual
      obtain ⟨resultEq, joinedEq⟩ := Library.ok_pair_inj returned
      have outEq : udpOut = after.sockets.udp.udp :=
        congrArg (fun state : Layers => state.upper.second) joinedEq
      cases resultEq
      exact admitted_staged_outer_selected_udp_bind storage facts live.startLive.2.2.2 free
        (by rw [← outEq]; exact ran)
  rw [ifaceEq]
  exact { live with
    related := related
    prior := reached
    quiet := ⟨by rw [tcpEq]; exact live.quiet.1, emptyNotice.trans live.quiet.2⟩
    startLive := ⟨{ live.startLive.1 with socketsReady := table.toSocketReady (_tcp := tcp) },
      live.startLive.2.1, table, outer⟩ }

variable {driver : device.Device D}

private theorem selected_live_reads_udp {s : iface.InterfaceOf R MB} {before after : Socks}
    {ctrl : Control} {joined : Layers} (_ : after.tcp.host = before.tcp.host)
    (udpEq : after.udp = before.udp)
    (live : PollLive s before ctrl joined) : PollLive s after ctrl joined := by
  refine ⟨{ live.1 with socketsReady := ?_ }, live.2.1, ?_, live.2.2.2⟩
  · unfold PrefixUdp.socketReady
    rw [udpEq]
    exact live.1.socketsReady
  · change UdpSocketTableInv udp after.udp
    rw [udpEq]
    exact live.2.2.1

/-- A sequence of the recorded native operations with typed selected binds
at their actual native endpoints. A bind records the facade return itself. -/
inductive NativeSelectedMixedCalls
    (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (deviceMtu : U32) : State → State → Type where
  | nil (state : State) : NativeSelectedMixedCalls driver tcp udp deviceMtu state state
  | segment {before middle after : State}
      (head : NativeMixedDeferredCalls driver tcp udp deviceMtu before middle)
      (rest : NativeSelectedMixedCalls driver tcp udp deviceMtu middle after) :
      NativeSelectedMixedCalls driver tcp udp deviceMtu before after
  | readWake {before middle after : State}
      (call : NativePublicWakeRead tcp udp before middle)
      (rest : NativeSelectedMixedCalls driver tcp udp deviceMtu middle after) :
      NativeSelectedMixedCalls driver tcp udp deviceMtu before after
  | readTcpReport {before middle after : State}
      (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
        tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
      (call : NativeTcpReportRead tcp before middle)
      (rest : NativeSelectedMixedCalls driver tcp udp deviceMtu middle after) :
      NativeSelectedMixedCalls driver tcp udp deviceMtu before after
  | bind {before middle after : State}
      (handle : sockets.UdpHandle) (endpoint : sockets.ListenEndpoint)
      (answer : core.result.Result Unit sockets.udp.BindError) (tag : handle.tag ≠ 0#u64)
      (ran : sockets.udp_calls.UdpSockets.bind udp before.sockets.udp handle endpoint =
        ok (answer, middle.sockets.udp))
      (tcpEq : middle.sockets.tcp = before.sockets.tcp)
      (ifaceEq : middle.ifaceState = before.ifaceState) (devEq : middle.dev = before.dev)
      (rest : NativeSelectedMixedCalls driver tcp udp deviceMtu middle after) :
      NativeSelectedMixedCalls driver tcp udp deviceMtu before after

inductive NativeSelectedMixedCalls.Observations :
    {before after : State} → NativeSelectedMixedCalls driver tcp udp deviceMtu before after → Prop where
  | nil (state : State) : Observations (.nil state)
  | segment {before middle after : State}
      {head : NativeMixedDeferredCalls driver tcp udp deviceMtu before middle}
      {rest : NativeSelectedMixedCalls driver tcp udp deviceMtu middle after}
      (observed : head.Observations) (tail : Observations rest) :
      Observations (.segment head rest)
  | readWake {before middle after : State}
      {call : NativePublicWakeRead tcp udp before middle}
      {rest : NativeSelectedMixedCalls driver tcp udp deviceMtu middle after}
      (observed : call.Observation) (tail : Observations rest) :
      Observations (.readWake call rest)
  | readTcpReport {before middle after : State}
      {entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
        tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst}
      {call : NativeTcpReportRead tcp before middle}
      {rest : NativeSelectedMixedCalls driver tcp udp deviceMtu middle after}
      (observed : call.Observation) (tail : Observations rest) :
      Observations (.readTcpReport entries call rest)
  | bind {before middle after : State} {handle : sockets.UdpHandle}
      {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.udp.BindError}
      {tag : handle.tag ≠ 0#u64}
      {ran : sockets.udp_calls.UdpSockets.bind udp before.sockets.udp handle endpoint =
        ok (answer, middle.sockets.udp)}
      {tcpEq : middle.sockets.tcp = before.sockets.tcp}
      {ifaceEq : middle.ifaceState = before.ifaceState} {devEq : middle.dev = before.dev}
      {rest : NativeSelectedMixedCalls driver tcp udp deviceMtu middle after}
      (tail : Observations rest) :
      Observations (.bind handle endpoint answer tag ran tcpEq ifaceEq devEq rest)

/-- Interleave checked binds with existing native segments, appending each
segment to the same reached joined history and installed-route history. -/
theorem native_selected_mixed_calls_at_reached_state
    (storage : UdpStorageLaws Udp) (facts : LayerFactsOf c₀ facts₀)
    (segmentReplay : ∀ {before middle : State} {ctrl : Control} {joined : Layers}
      {applied : iface.Addressing},
      (head : NativeMixedDeferredCalls driver tcp udp deviceMtu before middle) →
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) PollLive
        joined before.ifaceState before.sockets ctrl joined →
      InstalledRoutesFrom before.ifaceState applied →
      ∃ ctrlOut reached appliedOut, head.Observations ∧
        AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied middle appliedOut ∧
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) PollLive
          joined middle.ifaceState middle.sockets ctrlOut reached)
    {before after : State} {initial joined : Layers} {ctrl : Control} {applied : iface.Addressing}
    (calls : NativeSelectedMixedCalls driver tcp udp deviceMtu before after)
    (live : PollLiveStateByRows tcp udp ApiSelected PollLive initial before.ifaceState before.sockets ctrl joined)
    (installed : InstalledRoutesFrom before.ifaceState applied) :
    ∃ ctrlOut reached appliedOut, calls.Observations ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedOut ∧
      InstalledRoutesFrom after.ifaceState appliedOut ∧
      PollLiveStateByRows tcp udp ApiSelected PollLive initial after.ifaceState after.sockets ctrlOut reached := by
  induction calls generalizing ctrl joined applied with
  | nil state => exact ⟨ctrl, joined, applied, .nil state, .nil state applied, installed, live⟩
  | segment head _ ih =>
    obtain ⟨_, _, _, observed, routes, stepped⟩ := segmentReplay head live.replay_from_current installed
    obtain ⟨ctrlOut, reached, appliedOut, tail, routeTail, installedOut, endLive⟩ :=
      ih (PollLiveStateByRows.append_after_selected_bind live.prior stepped) (routes.keeps_routes_from installed)
    exact ⟨ctrlOut, reached, appliedOut, .segment observed tail, routes.append routeTail, installedOut, endLive⟩
  | readWake call _ ih =>
    obtain ⟨observed, middleEq⟩ := call.observe
    cases middleEq
    obtain ⟨ctrlOut, reached, appliedOut, tail, routes, installedOut, endLive⟩ := ih live installed
    exact ⟨ctrlOut, reached, appliedOut, .readWake observed tail, routes, installedOut, endLive⟩
  | readTcpReport entries call _ ih =>
    have keeps := call.keeps entries
    have stepped := keeps.live (live := PollLive) (fun _ _ _ _ _ hostEq udpEq atState =>
      selected_live_reads_udp hostEq udpEq atState) live
    have step : AppliedRoutesStep (driver := driver) (tcp := tcp) (udp := udp) _ applied _ applied :=
      .socket (congrArg (·.stack) keeps.ifaceState) (congrArg (·.cx.addressing) keeps.ifaceState)
        (congrArg (·.changed) keeps.ifaceState)
    obtain ⟨ctrlOut, reached, appliedOut, tail, routes, installedOut, endLive⟩ :=
      ih stepped (step.keeps_routes_from installed)
    exact ⟨ctrlOut, reached, appliedOut, .readTcpReport (call.observe entries) tail, .cons step routes,
      installedOut, endLive⟩
  | bind _ _ _ tag ran tcpEq ifaceEq _ _ ih =>
    have stepped := public_routedMixed_selected_bind_preserves_live storage facts live tag ran tcpEq ifaceEq
    have step : AppliedRoutesStep (driver := driver) (tcp := tcp) (udp := udp) _ applied _ applied :=
      .socket (congrArg (·.stack) ifaceEq) (congrArg (·.cx.addressing) ifaceEq) (congrArg (·.changed) ifaceEq)
    obtain ⟨ctrlOut, reached, appliedOut, tail, routes, installedOut, endLive⟩ :=
      ih stepped (step.keeps_routes_from installed)
    exact ⟨ctrlOut, reached, appliedOut, .bind tail, .cons step routes, installedOut, endLive⟩

#print axioms admitted_staged_outer_selected_udp_bind
#print axioms public_routedMixed_selected_bind_preserves_live
#print axioms native_selected_mixed_calls_at_reached_state

end StackGlue.Poll
