import StackProofs.Top.Glue.PollPublicRoutedMixedTrace
import StackProofs.Top.Glue.PollPublicMixedLifecycleSequence
import StackProofs.Top.Glue.PollDeferredRouteSequence
import StackProofs.Top.Glue.PollMixedAppliedRoutes

/-! # Inductive sequence and final-poll preservation for routed mixed TCP + UDP traces

Proves that `PublicRoutedMixedSequence` starting from `InterfaceOf.new` and
`SocketSet.new` preserves `AdmittedRouteLifecycleStagedLive`,
`InstalledContextRoutes`, `changed = false`, `UdpSocketTableInv`,
`RelatedByRows`, and `PollReach` while accumulating concrete per-step
observations (`PublicRoutedMixedSequenceObservations`), and wires the closing
public `InterfaceOf.poll` with the same step-local `MixedPollSyncAdmission`
witness for both native-TX and exact-TX drivers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedMixedSequenceInduction

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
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
variable {E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem routedMixed_staged_outer_tcp_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {stack : Stack R MB} {j : Layers}
    (st : AdmittedStagedOuter bundle linkLaws stack j) :
    ∃ g₃ h₃, Rel₃ j.upper.first g₃ h₃ := by
  rcases st with outer | ⟨_, _, staged⟩
  · obtain ⟨_, _, _, _, ⟨_, _, ⟨g₃, liveTcp⟩, _, _⟩, _⟩ := outer; exact ⟨g₃, _, liveTcp⟩
  · obtain ⟨_, _, _, _, ⟨_, _, ⟨g₃, liveTcp⟩, _, _⟩, _⟩ := staged; exact ⟨g₃, _, liveTcp⟩

private theorem socketOp_obs_of_ifaceEq {before after : State}
    (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
    (hChg : before.ifaceState.changed = false)
    (hTbl : UdpSocketTableInv udp after.sockets.udp) :
    PublicRoutedMixedStepObservation driver tcp udp before after :=
  .socketOp (by rw [ifaceEq]) devEq (by rw [ifaceEq]) (by rw [ifaceEq])
    (by rw [ifaceEq]; exact hChg) (by rw [ifaceEq]; exact SameInstalledRoutes.refl _)
    (by rw [ifaceEq]) (by rw [ifaceEq]) hTbl

/-- The native mixed call preserves the reached live state, including while an
addressing update is pending. When the immediate configuration invariant
holds, it also supplies the original public step observation. -/
private theorem admitted_routed_mixed_step_with_poll
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {lawSocketPred : Socks → Prop} {pollAdmission : State → time.Instant → Prop}
    {bundleInitial initial j : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ lawSocketPred)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (pollReplay : ∀ {before after : State} {joined : Layers} {control : Control}
      {timestamp : time.Instant} {answer : iface.PollResult},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial before.ifaceState before.sockets control joined →
      pollAdmission before timestamp →
      iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple) →
      ∃ controlOut final,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
          (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          initial after.ifaceState after.sockets controlOut final)
    {s₁ s₂ : State} {ctrl : Control}
    (hInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s₁.ifaceState s₁.sockets ctrl j)
    (step : PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission s₁ s₂) :
    ∃ ctrlOut final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial s₂.ifaceState s₂.sockets ctrlOut final ∧
      (InstalledContextRoutes s₁.ifaceState → s₁.ifaceState.changed = false →
        PublicRoutedMixedStepObservation driver tcp udp s₁ s₂ ∧
        InstalledContextRoutes s₂.ifaceState ∧ s₂.ifaceState.changed = false) := by
  have socketObs (ifaceEq : s₂.ifaceState = s₁.ifaceState) (devEq : s₂.dev = s₁.dev)
      (hTbl : UdpSocketTableInv udp s₂.sockets.udp)
      (installed : InstalledContextRoutes s₁.ifaceState)
      (unchanged : s₁.ifaceState.changed = false) :
      PublicRoutedMixedStepObservation driver tcp udp s₁ s₂ ∧
        InstalledContextRoutes s₂.ifaceState ∧ s₂.ifaceState.changed = false :=
    ⟨socketOp_obs_of_ifaceEq ifaceEq devEq unchanged hTbl, ifaceEq ▸ installed, ifaceEq ▸ unchanged⟩
  cases step with
  | configure addressing applied ran devEq sockEq =>
    obtain ⟨final, live⟩ := deferredRoute_iface_configure_step laws hInv copyValid ran
    rw [← sockEq] at live
    refine ⟨ctrl, final, live, ?_⟩
    intro installed unchanged
    cases applied with
    | false =>
      obtain ⟨obs, eq⟩ := publicRouteStepObservation_of_configure_false (driver := driver)
        (tcp := tcp) (udp := udp) ran devEq sockEq
      exact ⟨.routeAction (.configure addressing false) obs live.startLive.2.2.1,
        eq ▸ installed, eq ▸ unchanged⟩
    | true =>
      have ipEq : j.lower.upper = s₁.ifaceState.stack.ip := by rw [hInv.related.2]; rfl
      obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live hInv.startLive.2.2.2 ipEq
      obtain ⟨bounds, _, owed⟩ := laws.ipCommitReadback ipLive
      obtain ⟨obs, installedAfter⟩ := publicRouteStepObservation_of_configure_true (driver := driver)
        (tcp := tcp) (udp := udp) bounds owed ran devEq sockEq
      refine ⟨.routeAction (.configure addressing true) obs live.startLive.2.2.1, installedAfter, ?_⟩
      cases obs
      assumption
  | poll timestamp answer syncAdm ran =>
    obtain ⟨ctrlMid, jMid, hMid⟩ := pollReplay hInv syncAdm ran
    refine ⟨ctrlMid, jMid, hMid, ?_⟩
    intro installed unchanged
    have hStepObs := publicRouteStepObservation_of_poll unchanged ran
    obtain ⟨hSame, hCx, hChgMid⟩ := poll_keeps_installed_routes unchanged ran
    exact ⟨.routeAction (.poll timestamp answer) hStepObs hMid.startLive.2.2.1,
      installed.of_same hSame hCx, hChgMid⟩
  | add_tcp res ran ifaceEq devEq =>
    have hTblMid : UdpSocketTableInv udp s₂.sockets.udp := by
      rw [socketSet_add_tcp_keeps_udp ran]; exact hInv.startLive.2.2.1
    have hMid := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      (public_tcp_add_preserves_live (bundle := bundle) (routedMixed_live_to_empty_aid hInv) ran) hTblMid
    exact ⟨ctrl, j, ifaceEq ▸ hMid, socketObs ifaceEq devEq hTblMid⟩
  | listen h ep res ts' ran ifaceEq devEq sockEq =>
    have hTblMid : UdpSocketTableInv udp s₂.sockets.udp := by rw [sockEq]; exact hInv.startLive.2.2.1
    obtain ⟨jMid, hMid⟩ := public_tcp_listen_preserves_live (bundle := bundle) tcpRows
      (routedMixed_live_to_empty_aid hInv) ran
    have hMid' := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      hMid hInv.startLive.2.2.1
    exact ⟨ctrl, jMid, ifaceEq ▸ sockEq ▸ hMid', socketObs ifaceEq devEq hTblMid⟩
  | connect h remote ep res ts' cx' v6Adm ran ifaceEq devEq sockEq =>
    obtain ⟨hMtu, hAddr⟩ := tcpSockets_connect_keeps_addressing_and_mtu ran
    have hTblMid : UdpSocketTableInv udp s₂.sockets.udp := by rw [sockEq]; exact hInv.startLive.2.2.1
    have hTblUpd : UdpSocketTableInv udp ({ s₁.sockets with tcp := ts' }).udp := hInv.startLive.2.2.1
    obtain ⟨jMid, hMid⟩ := public_routedMixed_tcp_connect_preserves_live (bundle := bundle)
      (socketPred := fun sk => UdpSocketTableInv udp sk.udp) tcpRows
      (laws.fixedTcp rfl) v6Adm hInv hTblUpd ran
    have hStackEq : s₂.ifaceState.stack = s₁.ifaceState.stack := by rw [ifaceEq]
    have hAddrEq : s₂.ifaceState.cx.addressing = s₁.ifaceState.cx.addressing := by
      rw [ifaceEq]; exact hAddr
    have hMtuEq : s₂.ifaceState.cx.device_ip_mtu = s₁.ifaceState.cx.device_ip_mtu := by
      rw [ifaceEq]; exact hMtu
    refine ⟨ctrl, jMid, ifaceEq ▸ sockEq ▸ hMid, ?_⟩
    intro installed unchanged
    have hChgMid : s₂.ifaceState.changed = false := by rw [ifaceEq]; exact unchanged
    exact ⟨.socketOp hStackEq devEq hAddrEq hMtuEq hChgMid
      (by rw [hStackEq]; exact SameInstalledRoutes.refl _)
      (by rw [hStackEq]) (by rw [hStackEq]) hTblMid,
      installed.of_stack_and_addr_eq hStackEq hAddrEq, hChgMid⟩
  | set_options h opts res ts' ran ifaceEq devEq sockEq =>
    have hTblMid : UdpSocketTableInv udp s₂.sockets.udp := by rw [sockEq]; exact hInv.startLive.2.2.1
    obtain ⟨jMid, hMid⟩ := public_tcp_set_options_preserves_live (bundle := bundle) tcpRows
      (routedMixed_live_to_empty_aid hInv) ran
    have hMid' := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      hMid hInv.startLive.2.2.1
    exact ⟨ctrl, jMid, ifaceEq ▸ sockEq ▸ hMid', socketObs ifaceEq devEq hTblMid⟩
  | send_inplace h first payload back res ts' hNonempty hFits hRoom hWritten hSent ifaceEq devEq sockEq =>
    have hTblMid : UdpSocketTableInv udp s₂.sockets.udp := by rw [sockEq]; exact hInv.startLive.2.2.1
    obtain ⟨jMid, hMid⟩ := public_tcp_send_inplace_preserves_live (bundle := bundle) tcpRows tcpEntriesLaw
      hNonempty hFits (routedMixed_live_to_empty_aid hInv) hRoom hWritten hSent
    have hMid' := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      hMid hInv.startLive.2.2.1
    exact ⟨ctrl, jMid, ifaceEq ▸ sockEq ▸ hMid', socketObs ifaceEq devEq hTblMid⟩
  | consume h n res ts' ran ifaceEq devEq sockEq =>
    have hTblMid : UdpSocketTableInv udp s₂.sockets.udp := by rw [sockEq]; exact hInv.startLive.2.2.1
    obtain ⟨jMid, hMid⟩ := public_tcp_consume_preserves_live (bundle := bundle) tcpRows
      (routedMixed_live_to_empty_aid hInv) ran
    have hMid' := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      hMid hInv.startLive.2.2.1
    exact ⟨ctrl, jMid, ifaceEq ▸ sockEq ▸ hMid', socketObs ifaceEq devEq hTblMid⟩
  | send_slice h data res ts' hRowPos ran ifaceEq devEq sockEq =>
    have hTblMid : UdpSocketTableInv udp s₂.sockets.udp := by rw [sockEq]; exact hInv.startLive.2.2.1
    obtain ⟨g₃, h₃, hTcpLive⟩ := routedMixed_staged_outer_tcp_live hInv.startLive.2.2.2
    have hRowReady : ∀ at_ row,
        layer.Rows.row TcpRows s₁.sockets.tcp.host.rows at_ = ok (some row) →
        TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        (∀ n, res = .Ok n → 0 < n.val →
          row.orphaned = false ∧ s₁.sockets.tcp.host.clock.val ≤ row.now.val) := by
      intro at_ row hRow
      have hRowJ : layer.Rows.row TcpRows j.upper.first.rows at_ = ok (some row) :=
        (hInv.related.1.2 at_).symm.trans hRow
      exact ⟨(tcpRingWf hTcpLive hRowJ).1, hRowPos at_ row hRow⟩
    obtain ⟨jMid, hMid⟩ := public_tcp_send_slice_preserves_live (bundle := bundle) tcpRows
      tcpBufLw tcpBufInj (routedMixed_live_to_empty_aid hInv) hRowReady ran
    have hMid' := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      hMid hInv.startLive.2.2.1
    exact ⟨ctrl, jMid, ifaceEq ▸ sockEq ▸ hMid', socketObs ifaceEq devEq hTblMid⟩
  | recv_slice h out out' res ts' hRowPos ran ifaceEq devEq sockEq =>
    have hTblMid : UdpSocketTableInv udp s₂.sockets.udp := by rw [sockEq]; exact hInv.startLive.2.2.1
    obtain ⟨g₃, h₃, hTcpLive⟩ := routedMixed_staged_outer_tcp_live hInv.startLive.2.2.2
    have hRowReady : ∀ at_ row,
        layer.Rows.row TcpRows s₁.sockets.tcp.host.rows at_ = ok (some row) →
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer ∧
        (∀ n, res = .Ok n → 0 < n.val → s₁.sockets.tcp.host.clock.val ≤ row.now.val) := by
      intro at_ row hRow
      have hRowJ : layer.Rows.row TcpRows j.upper.first.rows at_ = ok (some row) :=
        (hInv.related.1.2 at_).symm.trans hRow
      exact ⟨(tcpRingWf hTcpLive hRowJ).2, hRowPos at_ row hRow⟩
    obtain ⟨jMid, hMid⟩ := public_tcp_recv_slice_preserves_live (bundle := bundle) tcpRows
      tcpBufLw (routedMixed_live_to_empty_aid hInv) hRowReady ran
    have hMid' := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      hMid hInv.startLive.2.2.1
    exact ⟨ctrl, jMid, ifaceEq ▸ sockEq ▸ hMid', socketObs ifaceEq devEq hTblMid⟩
  | close h res ts' ran ifaceEq devEq sockEq =>
    have hTblMid : UdpSocketTableInv udp s₂.sockets.udp := by rw [sockEq]; exact hInv.startLive.2.2.1
    obtain ⟨jMid, hMid⟩ := public_tcp_close_preserves_live (bundle := bundle) tcpRows
      (routedMixed_live_to_empty_aid hInv) ran
    have hMid' := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      hMid hInv.startLive.2.2.1
    exact ⟨ctrl, jMid, ifaceEq ▸ sockEq ▸ hMid', socketObs ifaceEq devEq hTblMid⟩
  | abort h res ts' ran ifaceEq devEq sockEq =>
    have hTblMid : UdpSocketTableInv udp s₂.sockets.udp := by rw [sockEq]; exact hInv.startLive.2.2.1
    obtain ⟨jMid, hMid⟩ := public_tcp_abort_preserves_live (bundle := bundle) tcpRows
      (routedMixed_live_to_empty_aid hInv) ran
    have hMid' := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      hMid hInv.startLive.2.2.1
    exact ⟨ctrl, jMid, ifaceEq ▸ sockEq ▸ hMid', socketObs ifaceEq devEq hTblMid⟩
  | remove_tcp h res ran ifaceEq devEq =>
    have hTblMid : UdpSocketTableInv udp s₂.sockets.udp := by
      rw [socketSet_remove_tcp_keeps_udp ran]; exact hInv.startLive.2.2.1
    obtain ⟨jMid, hMid⟩ := public_tcp_remove_preserves_live (bundle := bundle) tcpRows
      (routedMixed_live_to_empty_aid hInv) ran
    have hMid' := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      hMid hTblMid
    exact ⟨ctrl, jMid, ifaceEq ▸ hMid', socketObs ifaceEq devEq hTblMid⟩
  | release_tcp h res ran ifaceEq devEq =>
    have hTblMid : UdpSocketTableInv udp s₂.sockets.udp := by
      rw [socketSet_release_tcp_keeps_udp ran]; exact hInv.startLive.2.2.1
    obtain ⟨jMid, hMid⟩ := public_tcp_release_preserves_live (bundle := bundle) tcpRows
      (routedMixed_live_to_empty_aid hInv) ran
    have hMid' := routedMixed_live_of_empty_aid (socketPred := fun sk => UdpSocketTableInv udp sk.udp)
      hMid hTblMid
    exact ⟨ctrl, jMid, ifaceEq ▸ hMid', socketObs ifaceEq devEq hTblMid⟩
  | add_udp res ran ifaceEq devEq =>
    have hMid := public_routedMixed_udp_add_preserves_live entries hInv ran
    exact ⟨ctrl, _, ifaceEq ▸ hMid, socketObs ifaceEq devEq hMid.startLive.2.2.1⟩
  | udp_facade_stutter tcpEq udpEq tablePres ifaceEq devEq =>
    have hTblMid := tablePres hInv.startLive.2.2.1
    have hMid := public_routedMixed_udp_stutter_preserves_live hInv tcpEq udpEq
      (hTblMid.toSocketReady (_tcp := tcp)) hTblMid
    exact ⟨ctrl, j, ifaceEq ▸ hMid, socketObs ifaceEq devEq hTblMid⟩
  | permit_ipv4_bootstrap h res ran ifaceEq devEq =>
    obtain ⟨_, hMid⟩ := public_routedMixed_udp_permit_bootstrap_preserves_live udpLaws.rows hInv ran
    exact ⟨ctrl, _, ifaceEq ▸ hMid, socketObs ifaceEq devEq hMid.startLive.2.2.1⟩
  | end_ipv4_bootstrap h res hNz ran ifaceEq devEq =>
    obtain ⟨_, hMid⟩ := public_routedMixed_udp_end_bootstrap_preserves_live udpLaws.rows entries hNz hInv ran
    exact ⟨ctrl, _, ifaceEq ▸ hMid, socketObs ifaceEq devEq hMid.startLive.2.2.1⟩
  | udp_layer_call now cmd scratch scratch' ans ran tcpEq tooBigAfter tablePres ifaceEq devEq =>
    have hTblMid := tablePres hInv.startLive.2.2.1
    have hMid := public_routedMixed_udp_matched_call_preserves_live hInv tcpEq tooBigAfter
      (hTblMid.toSocketReady (_tcp := tcp)) hTblMid ran
    exact ⟨ctrl, _, ifaceEq ▸ hMid, socketObs ifaceEq devEq hTblMid⟩

/-- The native mixed call preserves the reached live state, including while an
addressing update is pending. When the immediate configuration invariant
holds, it also supplies the original public step observation. -/
theorem admitted_routed_mixed_step
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {bundleInitial initial j : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (lawsNoSync : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel UdpMem c facts n) (fun _ => False))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    {s₁ s₂ : State} {ctrl : Control}
    (hInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s₁.ifaceState s₁.sockets ctrl j)
    (step : PublicRoutedMixedStep driver tcp udp deviceMtu s₁ s₂) :
    ∃ ctrlOut final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial s₂.ifaceState s₂.sockets ctrlOut final ∧
      (InstalledContextRoutes s₁.ifaceState → s₁.ifaceState.changed = false →
        PublicRoutedMixedStepObservation driver tcp udp s₁ s₂ ∧
        InstalledContextRoutes s₂.ifaceState ∧ s₂.ifaceState.changed = false) := by
  refine admitted_routed_mixed_step_with_poll tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
    tcpRingWf lawsNoSync entries copyValid ?_ hInv step
  intro before after joined control timestamp answer live syncAdm ran
  have hTrim := poll_trimmed_of_native (start := before) (out := after) ran
  obtain ⟨controlOut, final, _, _, liveOut, _⟩ :=
    admitted_routedMixed_poll_step_dispatch (driver := trimmedDriver driver) (bundle := bundle)
      lawsNoSync (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws entries udpAddresses
      layerFacts copyValid sizeBound ipHeaderBound
      (fun t => trimmedDriver_exactTxGrant driver t)
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent live syncAdm.toTrimmed hTrim
  exact ⟨controlOut, final, liveOut⟩

/-- An arbitrary sequence of successful public calls uses the native
lower-drain clock at each poll and keeps the routed live state between calls. -/
theorem admitted_routed_mixed_sequence_at_reached_clock
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    {start out : State} {control : Control} {joined : Layers}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial start.ifaceState start.sockets control joined)
    (installed : InstalledContextRoutes start.ifaceState)
    (unchanged : start.ifaceState.changed = false)
    (seq : PublicRoutedMixedSequence.WithPollAdmission driver tcp udp deviceMtu (fun _ _ => True) start out) :
    ∃ controlOut final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial out.ifaceState out.sockets controlOut final ∧
      InstalledContextRoutes out.ifaceState ∧ out.ifaceState.changed = false ∧
      PublicRoutedMixedSequenceObservations driver tcp udp start out := by
  have pollReplay {before after : State} {j : Layers} {ctrl : Control}
      {timestamp : time.Instant} {answer : iface.PollResult}
      (inv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial before.ifaceState before.sockets ctrl j)
      (_ : True)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      ∃ ctrlOut final,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          initial after.ifaceState after.sockets ctrlOut final := by
    have hTrim := poll_trimmed_of_native (start := before) (out := after) ran
    obtain ⟨ctrlOut, final, _, _, liveOut, _⟩ :=
      admitted_routedMixed_poll_step_at_reached_clock (driver := trimmedDriver driver) laws
        (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws.rows entries copyValid sizeBound ipHeaderBound
        (fun t => trimmedDriver_exactTxGrant driver t)
        linkMediumStable ipPayloadFits bareIpMtus ethCoherent inv hTrim
    exact ⟨ctrlOut, final, liveOut⟩
  induction seq generalizing control joined with
  | nil state => exact ⟨control, joined, live, installed, unchanged, .nil state⟩
  | cons step rest ih =>
    obtain ⟨ctrlMid, mid, liveMid, observes⟩ := admitted_routed_mixed_step_with_poll
      tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj tcpRingWf laws entries copyValid pollReplay live step
    obtain ⟨head, installedMid, unchangedMid⟩ := observes installed unchanged
    obtain ⟨ctrlOut, final, liveOut, installedOut, unchangedOut, tail⟩ := ih liveMid installedMid unchangedMid
    exact ⟨ctrlOut, final, liveOut, installedOut, unchangedOut, .cons head tail⟩

/-- Arbitrary interleaved `PublicRoutedMixedSequence` starting from
`InterfaceOf.new` and `SocketSet.new` preserves
`AdmittedRouteLifecycleStagedLive`, `InstalledContextRoutes`, `changed = false`,
`UdpSocketTableInv`, `RelatedByRows`, and `PollReach`, returning the ordered
`PublicRoutedMixedSequenceObservations` for every step in the trace. -/
theorem admitted_routed_mixed_sequence
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lawsNoSync : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel UdpMem c facts n) (fun _ => False))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (seq : PublicRoutedMixedSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ out) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicRoutedMixedSequenceObservations driver tcp udp ⟨s, dev', ss⟩ out ∧
      InstalledContextRoutes out.ifaceState ∧
      out.ifaceState.changed = false ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final := by
  have hInitTbl := (udpSocketTableInv_of_new udpLaws.rows entries startUdp sockNew).1
  have hInitChg : s.changed = false :=
    (iface_new_initial_facts driver address linkSources ports dev dev' now s ifaceNew).changedFalse
  have hInitInst : InstalledContextRoutes s := installedContextRoutes_of_iface_new ifaceNew
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedRouteLifecycleStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
    tcpRows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew (hInitTbl.toSocketReady (_tcp := tcp)), rfl,
      hInitTbl, Or.inl seed.outerInv⟩
  have hRun : ∀ {a b : State} {ctrl : Control} {j : Layers},
      PublicRoutedMixedSequence driver tcp udp s.cx.device_ip_mtu a b →
      InstalledContextRoutes a.ifaceState →
      a.ifaceState.changed = false →
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s ss initControl) a.ifaceState a.sockets ctrl j →
      ∃ controlOut final,
        PublicRoutedMixedSequenceObservations driver tcp udp a b ∧
        InstalledContextRoutes b.ifaceState ∧
        b.ifaceState.changed = false ∧
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
          (AdmittedRouteLifecycleStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          (joinedView s ss initControl) b.ifaceState b.sockets controlOut final := by
    intro a b ctrl j steps hInst0 hChg0 hInv
    induction steps generalizing ctrl j with
    | nil st => exact ⟨ctrl, j, .nil st, hInst0, hChg0, hInv⟩
    | @cons s₁ s₂ s₃ step _ ih =>
      obtain ⟨ctrlMid, mid, live, observe⟩ :=
        admitted_routed_mixed_step tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
          tcpRingWf lawsNoSync entries udpAddresses layerFacts copyValid sizeBound ipHeaderBound
          linkMediumStable ipPayloadFits bareIpMtus ethCoherent hInv step
      obtain ⟨head, installed, unchanged⟩ := observe hInst0 hChg0
      obtain ⟨ctrlOut, final, tail, installedOut, unchangedOut, liveOut⟩ := ih installed unchanged live
      exact ⟨ctrlOut, final, .cons head tail, installedOut, unchangedOut, liveOut⟩
  obtain ⟨controlOut, final, hObs, hInst, hChg, hFinal⟩ := hRun seq hInitInst hInitChg hInitLive
  exact ⟨controlOut, final, hDevEq, hObs, hInst, hChg, hFinal.startLive.2.2.1,
    hFinal, hFinal.related, hFinal.prior⟩

/-- A native mixed history with addressing updates that are staged for a later
poll. Socket operations and further requests may occur before that poll. -/
inductive PublicMixedDeferredSequence.WithPollAdmission
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (pollAdmission : State → time.Instant → Prop) : State → State → Prop where
  | nil (s : State) : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission s s
  | mixed {before middle after : State}
      (call : PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before middle)
      (rest : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission middle after) :
      PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | setAddressing {before middle after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.set_addressing before.ifaceState addressing = ok middle.ifaceState)
      (devEq : middle.dev = before.dev) (sockEq : middle.sockets = before.sockets)
      (rest : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission middle after) :
      PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after

abbrev PublicMixedDeferredSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) : State → State → Prop :=
  PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu
    (MixedPollSyncAdmission driver tcp udp)

inductive PublicMixedDeferredObservations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | nil (s : State) : PublicMixedDeferredObservations driver tcp udp s s
  | cons {before middle after : State}
      (obs : PublicMixedDeferredObservation driver tcp udp before middle)
      (rest : PublicMixedDeferredObservations driver tcp udp middle after) :
      PublicMixedDeferredObservations driver tcp udp before after

theorem PublicMixedDeferredObservations.appliedRoutesHistory
    {before after : State}
    (obs : PublicMixedDeferredObservations driver tcp udp before after)
    (applied : iface.Addressing) :
    ∃ appliedAfter, AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp)
      before applied after appliedAfter := by
  induction obs generalizing applied with
  | nil s => exact ⟨applied, .nil s applied⟩
  | cons head _ ih =>
    obtain ⟨appliedMid, step⟩ := head.appliedRoutesStep (applied := applied)
    obtain ⟨appliedAfter, tail⟩ := ih appliedMid
    exact ⟨appliedAfter, .cons step tail⟩

/-- Replay all mixed and deferred calls on their original states. Each
completed poll records the native transmit trace and whether it accepted the
staged addressing, refused it, or had no update pending. -/
private theorem admitted_mixed_deferred_sequence_with_poll
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {lawSocketPred : Socks → Prop} {pollAdmission : State → time.Instant → Prop}
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ lawSocketPred)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (pollReplay : ∀ {before after : State} {joined : Layers} {control : Control}
      {timestamp : time.Instant} {answer : iface.PollResult},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial before.ifaceState before.sockets control joined →
      pollAdmission before timestamp →
      iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple) →
      ∃ controlOut final,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
          (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          initial after.ifaceState after.sockets controlOut final)
    {before after : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after) :
    ∃ ctrlOut final appliedAfter,
      PublicMixedDeferredObservations driver tcp udp before after ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedAfter ∧
      InstalledRoutesFrom after.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial after.ifaceState after.sockets ctrlOut final := by
  have replay :
      ∃ ctrlOut final, PublicMixedDeferredObservations driver tcp udp before after ∧
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
          (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          initial after.ifaceState after.sockets ctrlOut final := by
    clear installedBefore applied
    induction calls generalizing ctrl j with
    | nil s => exact ⟨ctrl, j, .nil s, stateInv⟩
    | @mixed start mid _ call _ ih =>
      have ipEq : j.lower.upper = start.ifaceState.stack.ip := by rw [stateInv.related.2]; rfl
      obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live stateInv.startLive.2.2.2 ipEq
      obtain ⟨bounds, _, owed⟩ := laws.ipCommitReadback ipLive
      have obs := public_mixed_deferred_observation_of_step bounds owed call
      obtain ⟨_, _, live, _⟩ :=
        admitted_routed_mixed_step_with_poll tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
          tcpRingWf laws entries copyValid pollReplay stateInv call
      obtain ⟨ctrlOut, final, tail, liveOut⟩ := ih live
      exact ⟨ctrlOut, final, .cons obs tail, liveOut⟩
    | @setAddressing start mid _ addressing ran devEq sockEq _ ih =>
      obtain ⟨ifaceEq, _, _, _, _, _, sameRoutes⟩ := iface_set_addressing_exact ran
      have obs : PublicMixedDeferredObservation driver tcp udp start mid :=
        .route (.setAddressing addressing) (.setAddressing addressing ifaceEq devEq sockEq sameRoutes)
      have live := deferredRoute_iface_set_addressing_step stateInv ran
      rw [← sockEq] at live
      obtain ⟨ctrlOut, final, tail, liveOut⟩ := ih live
      exact ⟨ctrlOut, final, .cons obs tail, liveOut⟩
  obtain ⟨ctrlOut, final, obs, liveOut⟩ := replay
  obtain ⟨appliedAfter, history⟩ := obs.appliedRoutesHistory applied
  exact ⟨ctrlOut, final, appliedAfter, obs, history, history.keeps_routes_from installedBefore, liveOut⟩

/-- Replay all mixed and deferred calls on their original states. Each
completed poll records the native transmit trace and whether it accepted the
staged addressing, refused it, or had no update pending. -/
theorem admitted_mixed_deferred_sequence
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (lawsNoSync : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel UdpMem c facts n) (fun _ => False))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    {before after : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : PublicMixedDeferredSequence driver tcp udp deviceMtu before after) :
    ∃ ctrlOut final appliedAfter,
      PublicMixedDeferredObservations driver tcp udp before after ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedAfter ∧
      InstalledRoutesFrom after.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial after.ifaceState after.sockets ctrlOut final := by
  refine admitted_mixed_deferred_sequence_with_poll tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
    tcpRingWf lawsNoSync entries copyValid ?_ stateInv installedBefore calls
  intro start out joined control timestamp answer live syncAdm ran
  have hTrim := poll_trimmed_of_native (start := start) (out := out) ran
  obtain ⟨ctrlOut, final, _, _, liveOut, _⟩ :=
    admitted_routedMixed_poll_step_dispatch (driver := trimmedDriver driver) (bundle := bundle)
      lawsNoSync (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws entries udpAddresses
      layerFacts copyValid sizeBound ipHeaderBound
      (fun t => trimmedDriver_exactTxGrant driver t)
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent live syncAdm.toTrimmed hTrim
  exact ⟨ctrlOut, final, liveOut⟩

/-- Replay all mixed and deferred calls on their original states. Each
completed poll records the native transmit trace and whether it accepted the
staged addressing, refused it, or had no update pending. -/
theorem admitted_mixed_deferred_sequence_at_reached_clock
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    {before after : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : PublicMixedDeferredSequence.WithPollAdmission driver tcp udp deviceMtu (fun _ _ => True) before after) :
    ∃ ctrlOut final appliedAfter,
      PublicMixedDeferredObservations driver tcp udp before after ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedAfter ∧
      InstalledRoutesFrom after.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial after.ifaceState after.sockets ctrlOut final := by
  have pollReplay {before after : State} {j : Layers} {ctrl : Control}
      {timestamp : time.Instant} {answer : iface.PollResult}
      (inv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial before.ifaceState before.sockets ctrl j)
      (_ : True)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      ∃ ctrlOut final,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          initial after.ifaceState after.sockets ctrlOut final := by
    have hTrim := poll_trimmed_of_native (start := before) (out := after) ran
    obtain ⟨ctrlOut, final, _, _, liveOut, _⟩ :=
      admitted_routedMixed_poll_step_at_reached_clock (driver := trimmedDriver driver) laws
        (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws.rows entries copyValid sizeBound ipHeaderBound
        (fun t => trimmedDriver_exactTxGrant driver t)
        linkMediumStable ipPayloadFits bareIpMtus ethCoherent inv hTrim
    exact ⟨ctrlOut, final, liveOut⟩
  exact admitted_mixed_deferred_sequence_with_poll tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
    tcpRingWf laws entries copyValid pollReplay stateInv installedBefore calls

/-- Interleaved `PublicRoutedMixedSequence` followed by a closing public
`InterfaceOf.poll` carrying the same step-local `MixedPollSyncAdmission`
witness (arbitrary native-TX driver). -/
theorem admitted_routed_mixed_then_poll_native_tx
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lawsNoSync : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel UdpMem c facts n) (fun _ => False))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (prefixSeq : PublicRoutedMixedSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicRoutedMixedSequenceObservations driver tcp udp ⟨s, dev', ss⟩ out ∧
      PublicRouteStepObservation driver tcp udp mid (.poll timestamp answer) out ∧
      InstalledContextRoutes out.ifaceState ∧
      out.ifaceState.changed = false ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        UdpConfiguredStableRel UdpMem c facts n final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃
          (udpConfiguredForm facts c) UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨ctrlMid, jMid, devEq, obsPre, hInstMid, hChgMid, _, hLiveMid, _, _⟩ :=
    admitted_routed_mixed_sequence (bundle := bundle) tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj
      tcpRingWf ifaceNew startTcp installed onDevice startUdp sockNew lawsNoSync entries udpAddresses
      layerFacts copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent
      seed prefixSeq
  have hTrim := poll_trimmed_of_native (start := mid) (out := out) returned
  obtain ⟨ctrlOut, final, _, _, hLiveOut, hLayers⟩ :=
    admitted_routedMixed_poll_step_dispatch (driver := trimmedDriver driver) (bundle := bundle)
      lawsNoSync (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws entries udpAddresses
      layerFacts copyValid sizeBound ipHeaderBound
      (fun t => trimmedDriver_exactTxGrant driver t)
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent hLiveMid finalSyncAdm.toTrimmed hTrim
  have hLastObs := publicRouteStepObservation_of_poll hChgMid returned
  obtain ⟨hSame, hCx, hChgOut⟩ := poll_keeps_installed_routes hChgMid returned
  have hInstOut := hInstMid.of_same hSame hCx
  exact ⟨ctrlOut, final, devEq,
    obsPre.snoc (.routeAction (.poll timestamp answer) hLastObs hLiveOut.startLive.2.2.1),
    hLastObs, hInstOut, hChgOut, hLiveOut.startLive.2.2.1, hLiveOut.related, hLiveOut.prior, hLayers,
    hLayers.unpacked⟩

/-- Exact-TX specialization of `admitted_routed_mixed_then_poll_native_tx`. -/
theorem admitted_routed_mixed_then_poll_exact_tx
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lawsNoSync : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel UdpMem c facts n) (fun _ => False))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (prefixSeq : PublicRoutedMixedSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicRoutedMixedSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩ out ∧
      PublicRouteStepObservationExactTx driver tcp udp mid (.poll timestamp answer) out ∧
      InstalledContextRoutes out.ifaceState ∧
      out.ifaceState.changed = false ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        UdpConfiguredStableRel UdpMem c facts n final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃
          (udpConfiguredForm facts c) UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨ctrlOut, final, devEq, obs, lastObs, hInst, hChg, hTbl, rows, reach, live, rest⟩ :=
    admitted_routed_mixed_then_poll_native_tx (bundle := bundle) tcpRows udpLaws tcpEntriesLaw tcpBufLw
      tcpBufInj tcpRingWf ifaceNew startTcp installed onDevice startUdp sockNew lawsNoSync entries
      udpAddresses layerFacts copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits
      bareIpMtus ethCoherent seed prefixSeq finalSyncAdm returned
  exact ⟨ctrlOut, final, devEq, obs.toExactTx exactTx, lastObs.toExactTx exactTx,
    hInst, hChg, hTbl, rows, reach, live, rest⟩

end RoutedMixedSequenceInduction

#print axioms admitted_routed_mixed_step
#print axioms admitted_routed_mixed_sequence_at_reached_clock
#print axioms admitted_routed_mixed_sequence
#print axioms admitted_mixed_deferred_sequence
#print axioms admitted_mixed_deferred_sequence_at_reached_clock
#print axioms admitted_routed_mixed_then_poll_native_tx
#print axioms admitted_routed_mixed_then_poll_exact_tx

end StackGlue.Poll
