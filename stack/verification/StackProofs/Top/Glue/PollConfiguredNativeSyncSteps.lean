import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore

/-! # Atomic native batch lifts on the staged outer chain invariant

Lifts the actual native whole-batch configuration operations (`Stack.configure`,
`Stack.set_acquiring4`, `InterfaceOf.sync_sockets_slow`) and single upper
transport calls (`Tcp` / `Udp` API calls) directly across `StagedOuter` and
`OuterChainInvAtLinkStage` without unrestricted `LinkRoutesStep`,
`IpRoutesStep`, or `UdpSyncStep` premises. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerSim (Ab)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (networkTakes transportsTakes)
open LinkLayerState LinkLayerTop LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

section NativeSyncSteps

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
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
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private abbrev PollTcpAb :=
  fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
    fictionet_interface_streams.tcp.TcpError

private abbrev PollPairRf :=
  layer.PairRefusal PollIpUp
    (fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)))

private abbrev PollPairEv (Q₃ X₃ : Type) :=
  Ev PollIpUp (layer.Either PollTcpAb Ab) (layer.Either layer.NoUnit layer.NoUnit)
    (layer.Either fictionet_interface_streams.tcp.TcpError fictionet_interface_datagrams_with_ports.RecvError)
    (fictionet_interface_datagrams.IpSend U32 Unit) PollPairRf
    (layer.Either Q₃ UdpLayerTop.UdpPullCall) (layer.Either X₃ UdpLayerTop.UdpPullAnswer)
    fictionet_interface_datagrams.SendRefusal

private abbrev PollOuterEv (Q₃ X₃ : Type) :=
  Ev (fictionet_interface_frames.Wire (Slice U8)) (layer.Either PollTcpAb Ab)
    (layer.Either layer.NoUnit layer.NoUnit)
    (layer.Either fictionet_interface_streams.tcp.TcpError fictionet_interface_datagrams_with_ports.RecvError)
    fictionet_interface_frames.Device fictionet_interface_frames.Device
    (layer.Either Q₃ UdpLayerTop.UdpPullCall) (layer.Either X₃ UdpLayerTop.UdpPullAnswer)
    fictionet_interface_datagrams.SendRefusal

private abbrev PollNetEv (Q₁ X₁ : Type) :=
  Ev (fictionet_interface_frames.Wire (Slice U8)) PollIpUp
    (fictionet_interface_datagrams.IpSend U32 Unit) PollPairRf
    fictionet_interface_frames.Device fictionet_interface_frames.Device Q₁ X₁
    fictionet_interface_datagrams.SendRefusal

private abbrev liftFirstEv {Q₃ X₃ : Type} : PollTcpEv Q₃ X₃ → PollPairEv Q₃ X₃ :=
  Ev.lift .First .First .First .Refused .First .First

private abbrev liftSecondEv {Q₃ X₃ : Type} : UdpPullHistoryItem → PollPairEv Q₃ X₃ :=
  Ev.lift .Second .Second .Second .Refused .Second .Second

private theorem pullHistoryOfReports_props (reports : List Ab) :
    arrivals (pullHistoryOfReports reports) = [] ∧
    faileds (pullHistoryOfReports reports) = [] ∧
    belows (pullHistoryOfReports reports) = [] ∧
    came (pullHistoryOfReports reports) = [] ∧
    downs (pullHistoryOfReports reports) = [] ∧
    losts (pullHistoryOfReports reports) = [] ∧
    deferreds (pullHistoryOfReports reports) = [] ∧
    waitings (pullHistoryOfReports reports) = [] ∧
    resolvings (pullHistoryOfReports reports) = [] ∧
    failedUps (pullHistoryOfReports reports) = [] := by
  induction reports with
  | nil => simp [pullHistoryOfReports]
  | cons r rs ih =>
    simp only [pullHistoryOfReports, List.flatMap_cons] at ih ⊢
    simp [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1,
      ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.1,
      ih.2.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2.2]

private theorem ev_lift_pullHistoryOfReports_props
    {Q₃ X₃ : Type} (reports : List Ab) :
    let es := (pullHistoryOfReports reports).map (liftSecondEv (Q₃ := Q₃) (X₃ := X₃))
    belows es = [] ∧ came es = [] ∧ downs es = [] ∧ losts es = [] ∧
    deferreds es = [] ∧ waitings es = [] ∧ resolvings es = [] ∧
    faileds es = [] ∧ failedUps es = [] := by
  induction reports with
  | nil => simp [pullHistoryOfReports]
  | cons r rs ih =>
    simp only [pullHistoryOfReports, List.flatMap_cons, List.map_append] at ih ⊢
    simp [liftSecondEv, Ev.lift, Told.lift, Asked.lift, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1,
      ih.2.2.2.2.1, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.1,
      ih.2.2.2.2.2.2.2.2]

private theorem outer_reports_history_props
    {Q₃ X₃ : Type} (reports : List Ab) :
    let esUp : List (PollPairEv Q₃ X₃) := (pullHistoryOfReports reports).map liftSecondEv
    let esH : List (PollOuterEv Q₃ X₃) :=
      reports.flatMap (fun r => [.above (.call (.Second (.inr ()))), .up (.answer (.Second (.inr (.Up r))))])
    belows esH = [] ∧ came esH = [] ∧ downs esH = [] ∧ losts esH = [] ∧
    deferreds esH = [] ∧ resolvings esH = [] ∧ failedUps esH = [] ∧
    outs esH = ups esUp ∧ aboves esH = aboves esUp := by
  induction reports with
  | nil => simp [pullHistoryOfReports]
  | cons r rs ih =>
    simp only [pullHistoryOfReports, List.flatMap_cons, List.map_append] at ih ⊢
    simp [liftSecondEv, Ev.lift, Told.lift, Asked.lift, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1,
      ih.2.2.2.2.1, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.1,
      ih.2.2.2.2.2.2.2.2]

theorem chainInv_upper_reports_step
    {Q₁ X₁ Q₃ X₃ : Type}
    {I₁ : Network R MB → List (PollNetEv Q₁ X₁) → Prop}
    {I₃ : fictionet_layer_tcp.Tcp TM B G C O → List (PollTcpEv Q₃ X₃) → Prop}
    {I₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List UdpPullHistoryItem → Prop}
    {s : Layers} {t' : fictionet_layer_tcp.Tcp TM B G C O}
    {u' : fictionet_layer_udp.Udp UM U P Rows Addr} {H : List (PollOuterEv Q₃ X₃)}
    (hChain : ChainInv (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      I₁ (PairInv ipUpRouted I₃ I₄) s H)
    (hT' : ∀ {h₃}, I₃ s.upper.first h₃ → I₃ t' h₃)
    (hU' : ∀ {h₄}, I₄ s.upper.second h₄ →
      ∃ reports : List Ab, I₄ u' (h₄ ++ pullHistoryOfReports reports)) :
    ∃ H', ChainInv (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      I₁ (PairInv ipUpRouted I₃ I₄)
      { s with upper := { s.upper with first := t', second := u' } } H' := by
  obtain ⟨hNet, hTrans, hLow, ⟨h₃, h₄, hI₃, hI₄, hMerge⟩, hLk, hBel, hCam, hDwn, hOut, hAbv, hLst, hDef⟩ := hChain
  obtain ⟨reports, hI₄'⟩ := hU' hI₄
  let esUp : List (PollPairEv Q₃ X₃) := (pullHistoryOfReports reports).map liftSecondEv
  let esH : List (PollOuterEv Q₃ X₃) :=
    reports.flatMap (fun r => [.above (.call (.Second (.inr ()))), .up (.answer (.Second (.inr (.Up r))))])
  have hProps := ev_lift_pullHistoryOfReports_props (Q₃ := Q₃) (X₃ := X₃) reports
  have hEsH := outer_reports_history_props (Q₃ := Q₃) (X₃ := X₃) reports
  obtain ⟨hArr, hFail, _⟩ := pullHistoryOfReports_props reports
  refine ⟨H ++ esH, hNet, hTrans ++ esUp, hLow,
    ⟨h₃, h₄ ++ pullHistoryOfReports reports, hT' hI₃, hI₄',
      Merge.second (pullHistoryOfReports reports) hMerge
        (fun b hb => by rw [hArr] at hb; cases hb) hFail⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by rw [came_append, hProps.2.1, List.append_nil]; exact hLk.up,
      by rw [downs_append, hProps.2.2.1, List.append_nil]; exact hLk.down,
      by rw [faileds_append, hProps.2.2.2.2.2.2.2.1, List.append_nil]; exact hLk.failed,
      by rw [waitings_append, hProps.2.2.2.2.2.1, List.append_nil]; exact hLk.waiting⟩
  · rw [belows_append, hEsH.1, List.append_nil]; exact hBel
  · rw [came_append, hEsH.2.1, List.append_nil]; exact hCam
  · rw [downs_append, hEsH.2.2.1, List.append_nil]; exact hDwn
  · rw [outs_append, ups_append, hOut, hEsH.2.2.2.2.2.2.2.1]
  · rw [aboves_append, aboves_append, hAbv, hEsH.2.2.2.2.2.2.2.2]
  · rcases hLst with hNil | hPairHeld
    · left; rw [losts_append, hNil, hEsH.2.2.2.1]; rfl
    · right; exact hPairHeld
  · exact ⟨by rw [deferreds_append, hEsH.2.2.2.2.1, List.append_nil]; exact hDef.lower,
      by rw [deferreds_append, deferreds_append, hProps.2.2.2.2.1, hEsH.2.2.2.2.1,
             List.append_nil, List.append_nil]; exact hDef.upper,
      by rw [resolvings_append, hEsH.2.2.2.2.2.1, List.append_nil,
             resolvings_append, hProps.2.2.2.2.2.2.1, List.append_nil]; exact hDef.resolving,
      by rw [failedUps_append, hEsH.2.2.2.2.2.2.1, List.append_nil,
             failedUps_append, hProps.2.2.2.2.2.2.2.2, List.append_nil]; exact hDef.failed⟩

/-- Atomic whole-batch lift of native `Stack.configure = ok (true, out)` on
`StagedOuter`: uses `laws.linkLaws.configure_batch` and `laws.ipConfigure`
with zero `LinkRoutesStep`, zero `IpRoutesStep`, and zero `clockAligned`. -/
theorem stagedOuter_stack_configure
    {bundleInitial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄)
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {pre : Layers}
    (hLinkEq : pre.lower.lower = before.link) (hIpEq : pre.lower.upper = before.ip)
    (hClk : before.link.now.val ≤ before.last_now.val)
    (hcfg : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (st : StagedOuter bundle laws.linkLaws before pre) :
    StagedOuter bundle laws.linkLaws out
      { pre with lower := { pre.lower with lower := out.link, upper := out.ip } } := by
  obtain ⟨t₀, ht₀, H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, hL⟩, ⟨g₂, hI⟩, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩ :=
    st.to_stage hLinkEq hClk
  rw [hLinkEq] at hL
  rw [hIpEq] at hI
  obtain ⟨t₁, es₁, ht₁, hL'⟩ := laws.linkLaws.configure_batch hL ht₀ hClk hcfg
  obtain ⟨es₂, hI'⟩ := laws.ipConfigure hI hcfg
  exact Or.inr ⟨t₁, ht₁, H, hNet, hTrans,
    ⟨hC', ⟨h₁, h₂, ⟨g₁ ++ es₁, hL'⟩, ⟨g₂ ++ es₂, hI'⟩, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩

/-- Native `Stack.set_acquiring4` preserves `StagedOuter` across both aligned
and clock-lagged Link stages via `laws.ipAcquire`. -/
theorem stagedOuter_set_acquiring4
    {bundleInitial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄)
    {before after : Stack R MB} {active : Bool} {pre : Layers}
    (hLinkEq : pre.lower.lower = before.link) (hIpEq : pre.lower.upper = before.ip)
    (hClk : before.link.now.val ≤ before.last_now.val)
    (hrun : Stack.set_acquiring4 before active = ok after)
    (st : StagedOuter bundle laws.linkLaws before pre) :
    StagedOuter bundle laws.linkLaws after
      { pre with lower := { pre.lower with upper := after.ip } } := by
  have hEqIp : fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) before.ip
      (acquiringEnabled before.link.medium active) = ok after.ip ∧
      after.link = before.link ∧ after.last_now = before.last_now := by
    unfold Stack.set_acquiring4 at hrun
    cases hmed : before.link.medium with
    | Ethernet =>
      simp only [hmed, acquiringEnabled, Bool.and_true] at hrun ⊢
      obtain ⟨ip', hip, hrun⟩ := Library.bind_ok_inv hrun
      cases Library.ok_inj hrun
      exact ⟨hip, rfl, rfl⟩
    | Ip =>
      simp only [hmed, acquiringEnabled, Bool.and_false] at hrun ⊢
      obtain ⟨ip', hip, hrun⟩ := Library.bind_ok_inv hrun
      cases Library.ok_inj hrun
      exact ⟨hip, rfl, rfl⟩
  obtain ⟨hSetIp, hLinkAfter, hLastAfter⟩ := hEqIp
  obtain ⟨t₀, ht₀, H, hOuter⟩ := st.to_stage hLinkEq hClk
  refine Or.inr ⟨t₀, hLastAfter.symm ▸ ht₀, H, ?_⟩
  exact chain_outer_ip_routes_step (ci := ipLessonCall) (ai := ipLessonAnswer)
    (oq := some (RfcFormIpReading.IpCall.acquiring (acquiringEnabled before.link.medium active)))
    (fun _ hq => by cases hq; rfl) hOuter (fun h₂ ⟨g₂, hI⟩ => by
      rw [hIpEq] at hI
      obtain ⟨ip', hSet', hI'⟩ := laws.ipAcquire before.link before.ip g₂ h₂ active hI
      cases Library.ok_inj (hSetIp.symm.trans hSet')
      exact ⟨g₂ ++ [laws.event (acquiringEnabled before.link.medium active)], hI'⟩)

/-- Replay the native socket-sync writebacks and report history independently
of whether the poll carries a strict or admitted IP spec. -/
theorem native_socket_sync_rows_and_component_history
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {sourceReady : Stack R MB → Prop}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ sourceReady)
    (tcpRows : RowsLawful TcpRows)
    (tcpUnblocked : ∀ {t l h}, Rel₃ t l h →
      ∃ next, (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked t = ok next ∧ Rel₃ next l h)
    {s : iface.InterfaceOf R MB} {ss next : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : LowerStackReady s.stack)
    (udpReady : PrefixUdp.socketReady udp ss)
    (sources : sourceReady s.stack)
    (admission : allowTcp = true ∨ s.cx.device_ip_mtu = ss.tcp.host.device_mtu)
    (ran : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok next) :
    ∃ (t : fictionet_layer_tcp.Tcp TM B G C O) (u : fictionet_layer_udp.Udp UM U P Rows Addr),
      let final := { joined with upper := { joined.upper with first := t, second := u } }
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows s next control final ∧
      (∀ {h₃}, (∃ l, Rel₃ joined.upper.first l h₃) → ∃ l', Rel₃ t l' h₃) ∧
      (∀ {h₄}, (∃ l, Rel₄ joined.upper.second l h₄) →
        ∃ reports, ∃ l', Rel₄ u l' (h₄ ++ pullHistoryOfReports reports)) := by
  obtain ⟨addrs, uPre, uSized, uDrained, uChecked, tMtu, steps⟩ := sync_sockets_slow_factor ran
  have hUnb := steps.unblocked s.stack.turn control.holder
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, control.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at hUnb
  obtain ⟨tUnb, hTcpUnb, hUnb⟩ := Library.bind_ok_inv hUnb
  obtain ⟨uUnb, hUdpUnb, hUnb⟩ := Library.bind_ok_inv hUnb
  have hPairInj := Library.ok_inj hUnb
  have hTcpEq : tUnb = next.tcp.host := by
    simpa only [layer.Pair.mk.injEq] using congrArg layer.Pair.first hPairInj
  have hUdpEq : uUnb = next.udp.udp := by
    simpa only [layer.Pair.mk.injEq] using congrArg layer.Pair.second hPairInj
  rw [hTcpEq] at hTcpUnb
  have hMtuRowEq : tMtu.rows = ss.tcp.host.rows := by
    have hMtuStep := steps.setDeviceMtu
    unfold fictionet_layer_tcp.Tcp.set_device_mtu at hMtuStep
    cases Library.ok_inj hMtuStep
    rfl
  have hInputRows : RowsAgree TcpRows tMtu.rows joined.upper.first.rows := by
    rw [hMtuRowEq]; exact related.1
  obtain ⟨written, hJoinedUnb, hRowsAgree⟩ := tcp_unblocked_rows tcpRows hInputRows hTcpUnb
  let beforeView : Socks := { ss with tcp := { ss.tcp with host := { ss.tcp.host with rows := joined.upper.first.rows } } }
  let afterView : Socks := { next with tcp := { next.tcp with host := { next.tcp.host with rows := written } } }
  have hFinalRel : RelatedByRows TcpRows s next control (joinedView s afterView control) := ⟨hRowsAgree, rfl⟩
  have hFinalReach : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      (joinedView s afterView control) := by
    have hObs : SyncSocketsSlowSteps tcp udp s beforeView afterView addrs uPre uSized uDrained uChecked
        { tMtu with rows := joined.upper.first.rows } := by
      refine ⟨steps.setAddresses, steps.preDrain, steps.preDrainEmpty, steps.setSizes, steps.postDrain,
        steps.postDrainEmpty, steps.checkSources, ?_, ?_⟩
      · have hS := steps.setDeviceMtu
        unfold fictionet_layer_tcp.Tcp.set_device_mtu at hS ⊢
        cases Library.ok_inj hS
        rfl
      · intro turn holder
        change (do
          let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked { tMtu with rows := joined.upper.first.rows }
          let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
          ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, turn, holder⟩ :
            TransportPair TM UM B G C O U P Rows Addr)) = _
        have hTcpUnb' : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked
            { tMtu with rows := joined.upper.first.rows } = ok afterView.tcp.host := hJoinedUnb
        rw [hTcpUnb', Std.bind_tc_eq, Std.bind_ok, hUdpUnb, Std.bind_tc_eq, Std.bind_ok, hUdpEq]
    have hSub := sync_sockets_slow_steps_reach_with_sync_admission
      (deviceMtu := deviceMtu) (api := chainAcquireApi (openPollApi tcp udp deviceMtu))
      (ss := beforeView) (ss' := afterView) admission (fun base => base.withAcquireCalls)
      Reach.start related.2 hObs
    exact prior.append (with_addressed_transport_api hSub.withRoutesCalls)
  have hJoinedEq : joinedView s afterView control =
      { joined with upper := { joined.upper with
        first := { next.tcp.host with rows := written }, second := next.udp.udp } } := by
    rw [related.2]; rfl
  have hTcpStep : ∀ {h₃}, (∃ l, Rel₃ joined.upper.first l h₃) →
      ∃ l', Rel₃ { next.tcp.host with rows := written } l' h₃ := by
    rintro h₃ ⟨l₃, hR₃⟩
    have hMtuRel : ∃ l₃', Rel₃ { tMtu with rows := joined.upper.first.rows } l₃' h₃ := by
      cases hAllow : allowTcp with
      | false =>
        have hSame : s.cx.device_ip_mtu = ss.tcp.host.device_mtu := admission.resolve_left (by simp [hAllow])
        have hEqT : tMtu = ss.tcp.host := (Library.ok_inj ((TcpTop.set_device_mtu_same hSame.symm).symm.trans steps.setDeviceMtu)).symm
        have hEqJoined : ({ tMtu with rows := joined.upper.first.rows } : fictionet_layer_tcp.Tcp TM B G C O) =
            joined.upper.first := by
          rw [hEqT, related.2]; rfl
        rw [hEqJoined]; exact ⟨l₃, hR₃⟩
      | true =>
        have hRunMtu : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
            joined.upper.first s.cx.device_ip_mtu = ok { tMtu with rows := joined.upper.first.rows } := by
          have hS := steps.setDeviceMtu
          have hJFirst : joined.upper.first = { ss.tcp.host with rows := joined.upper.first.rows } := by
            rw [related.2]; rfl
          rw [hJFirst]
          unfold fictionet_layer_tcp.Tcp.set_device_mtu at hS ⊢
          cases Library.ok_inj hS
          rfl
        exact laws.tcpSync hAllow ⟨l₃, hR₃⟩ hRunMtu
    obtain ⟨l₃', hR₃'⟩ := hMtuRel
    obtain ⟨t'', hU'', hR₃''⟩ := tcpUnblocked hR₃'
    cases Library.ok_inj (hJoinedUnb.symm.trans hU'')
    exact ⟨l₃', hR₃''⟩
  have hUdpSecEq : joined.upper.second = ss.udp.udp := by rw [related.2]; rfl
  have hUdpStep : ∀ {h₄}, (∃ l, Rel₄ joined.upper.second l h₄) →
      ∃ reports, ∃ l', Rel₄ next.udp.udp l' (h₄ ++ pullHistoryOfReports reports) := by
    intro h₄ hI₄
    rw [hUdpSecEq] at hI₄
    exact laws.udpSyncBatch ready udpReady sources hI₄ ran
  rw [hJoinedEq] at hFinalReach hFinalRel
  exact ⟨_, _, hFinalReach, hFinalRel, hTcpStep, hUdpStep⟩

/-- Atomic whole-batch lift of native `InterfaceOf.sync_sockets_slow` across
`StagedOuter`: preserves both aligned and clock-lagged Link stages, discharges
TCP MTU admission directly from `laws.fixedTcp` when `allowTcp = false`, and
uses `laws.udpSyncBatch` with zero `UdpSyncStep`. -/
theorem stagedOuter_sync_sockets_slow_atomic
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄)
    (tcpRows : RowsLawful TcpRows)
    {s : iface.InterfaceOf R MB} {ss next : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : LowerStackReady s.stack)
    (udpReady : PrefixUdp.socketReady udp ss)
    (contextMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (st : StagedOuter bundle laws.linkLaws s.stack joined)
    (ran : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok next) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows s next control final ∧
      StagedOuter bundle laws.linkLaws s.stack final := by
  have admission : allowTcp = true ∨ s.cx.device_ip_mtu = ss.tcp.host.device_mtu := by
    cases hAllow : allowTcp with
    | true => exact Or.inl rfl
    | false =>
      right
      obtain ⟨g₃, h₃, hRel₃⟩ := st.tcp_live
      have hMtuJoined : joined.upper.first.device_mtu = deviceMtu := laws.fixedTcp hAllow hRel₃
      have hMtuEq : joined.upper.first.device_mtu = ss.tcp.host.device_mtu :=
        congrArg (fun j : Layers => j.upper.first.device_mtu) related.2
      exact (contextMtu hAllow).trans (hMtuJoined.symm.trans hMtuEq)
  obtain ⟨_, _, reach, rows, tcpStep, udpStep⟩ :=
    native_socket_sync_rows_and_component_history laws tcpRows (fun rel => bundle.m₃.unblocked rel)
      prior related ready udpReady trivial admission ran
  refine ⟨_, reach, rows, ?_⟩
  rcases st with ⟨H, hChain⟩ | ⟨t₀, ht₀, H, hChain⟩
  · exact Or.inl (chainInv_upper_reports_step hChain tcpStep udpStep)
  · exact Or.inr ⟨t₀, ht₀, chainInv_upper_reports_step hChain tcpStep udpStep⟩

/-- Single upper-layer `call` (TCP or UDP) preserves both `OuterChainInv` and
`OuterChainInvAtLinkStage` verbatim without touching `s.lower`. -/
theorem chainInv_upper_first_call
    {Q₁ X₁ : Type}
    {I₁ : Network R MB → List (PollNetEv Q₁ X₁) → Prop}
    {I₃ : fictionet_layer_tcp.Tcp TM B G C O →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {I₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List UdpPullHistoryItem → Prop}
    {s : Layers} {q : TcpLayerTopJoin.TcpSettleCall} {x : TcpLayerTopJoin.TcpSettleAnswer}
    {t' : fictionet_layer_tcp.Tcp TM B G C O}
    {H : List (PollOuterEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer)}
    (inv : ChainInv (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      I₁ (PairInv ipUpRouted I₃ I₄) s H)
    (advance : ∀ {h}, I₃ s.upper.first h →
      I₃ t' (h ++ [.above (.call q), .up (.answer x)])) :
    ∃ H', ChainInv (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      I₁ (PairInv ipUpRouted I₃ I₄) { s with upper := { s.upper with first := t' } } H' := by
  obtain ⟨hNet, hTrans, hLow, ⟨h₃, h₄, hI₃, hI₄, hMerge⟩, hLk, hBel, hCam, hDwn, hOut, hAbv, hLst, hDef⟩ := inv
  let es : List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) :=
    [.above (.call q), .up (.answer x)]
  let esUp : List (PollPairEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) :=
    es.map liftFirstEv
  let esH : List (PollOuterEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) :=
    [.above (.call (.First q)), .up (.answer (.First x))]
  refine ⟨H ++ esH, hNet, hTrans ++ esUp, hLow,
    ⟨h₃ ++ es, h₄, advance hI₃, hI₄,
      Merge.first es hMerge (fun _ hb => by simp [es] at hb) (by simp [es])⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simpa [esUp, es, liftFirstEv, Ev.lift, Told.lift, Asked.lift] using hLk.up,
      by simpa [esUp, es, liftFirstEv, Ev.lift, Told.lift, Asked.lift] using hLk.down,
      by simpa [esUp, es, liftFirstEv, Ev.lift, Told.lift, Asked.lift] using hLk.failed,
      by simpa [esUp, es, liftFirstEv, Ev.lift, Told.lift, Asked.lift] using hLk.waiting⟩
  · simpa [esH] using hBel
  · simpa [esH] using hCam
  · simpa [esH] using hDwn
  · simpa [esH, esUp, es, liftFirstEv, Ev.lift, Told.lift, Asked.lift] using hOut
  · simpa [esH, esUp, es, liftFirstEv, Ev.lift, Told.lift, Asked.lift] using hAbv
  · rcases hLst with hNil | hPairHeld
    · left; simpa [esH] using hNil
    · right; exact hPairHeld
  · exact ⟨by simpa [esH] using hDef.lower,
      by simpa [esH, esUp, es, liftFirstEv, Ev.lift, Told.lift, Asked.lift] using hDef.upper,
      by simpa [esH, esUp, es, liftFirstEv, Ev.lift, Told.lift, Asked.lift] using hDef.resolving,
      by simpa [esH, esUp, es, liftFirstEv, Ev.lift, Told.lift, Asked.lift] using hDef.failed⟩

theorem outerChainInvAtLinkStage_upper_first_call
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} {targetClock now : U64}
    {s : Layers} {q : TcpLayerTopJoin.TcpSettleCall} {x : TcpLayerTopJoin.TcpSettleAnswer}
    {t' : fictionet_layer_tcp.Tcp TM B G C O}
    (inv : OuterChainInvAtLinkStage bundle linkLaws targetClock s)
    (adm : (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu).admits s.upper.first q)
    (call : (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu).call s.upper.first now q = ok (x, t')) :
    OuterChainInvAtLinkStage bundle linkLaws targetClock
      { s with upper := { s.upper with first := t' } } := by
  obtain ⟨_, chain⟩ := inv
  refine chainInv_upper_first_call (q := q) (x := x) chain ?_
  rintro h ⟨_, live⟩
  obtain ⟨_, _, _, actual, after, _, _⟩ := bundle.m₃.call now q adm live
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (call.symm.trans actual)
  exact ⟨_, after⟩

/-- Single upper-layer UDP `call` preserves `OuterChainInvAtLinkStage` verbatim
without touching `s.lower`. -/
theorem chainInv_upper_second_call
    {Q₁ X₁ : Type}
    {I₁ : Network R MB → List (PollNetEv Q₁ X₁) → Prop}
    {I₃ : fictionet_layer_tcp.Tcp TM B G C O →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {I₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List UdpPullHistoryItem → Prop}
    {s : Layers} {q : UdpLayerTop.UdpPullCall} {x : UdpLayerTop.UdpPullAnswer}
    {u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {H : List (PollOuterEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer)}
    (inv : ChainInv (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      I₁ (PairInv ipUpRouted I₃ I₄) s H)
    (advance : ∀ {h}, I₄ s.upper.second h →
      I₄ u' (h ++ [.above (.call q), .up (.answer x)])) :
    ∃ H', ChainInv (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      I₁ (PairInv ipUpRouted I₃ I₄) { s with upper := { s.upper with second := u' } } H' := by
  obtain ⟨hNet, hTrans, hLow, ⟨h₃, h₄, hI₃, hI₄, hMerge⟩, hLk, hBel, hCam, hDwn, hOut, hAbv, hLst, hDef⟩ := inv
  let es : List UdpPullHistoryItem := [.above (.call q), .up (.answer x)]
  let esUp : List (PollPairEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) :=
    es.map liftSecondEv
  let esH : List (PollOuterEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) :=
    [.above (.call (.Second q)), .up (.answer (.Second x))]
  refine ⟨H ++ esH, hNet, hTrans ++ esUp, hLow,
    ⟨h₃, h₄ ++ es, hI₃, advance hI₄,
      Merge.second es hMerge (fun _ hb => by simp [es] at hb) (by simp [es])⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simpa [esUp, es, liftSecondEv, Ev.lift, Told.lift, Asked.lift] using hLk.up,
      by simpa [esUp, es, liftSecondEv, Ev.lift, Told.lift, Asked.lift] using hLk.down,
      by simpa [esUp, es, liftSecondEv, Ev.lift, Told.lift, Asked.lift] using hLk.failed,
      by simpa [esUp, es, liftSecondEv, Ev.lift, Told.lift, Asked.lift] using hLk.waiting⟩
  · simpa [esH] using hBel
  · simpa [esH] using hCam
  · simpa [esH] using hDwn
  · simpa [esH, esUp, es, liftSecondEv, Ev.lift, Told.lift, Asked.lift] using hOut
  · simpa [esH, esUp, es, liftSecondEv, Ev.lift, Told.lift, Asked.lift] using hAbv
  · rcases hLst with hNil | hPairHeld
    · left; simpa [esH] using hNil
    · right; exact hPairHeld
  · exact ⟨by simpa [esH] using hDef.lower,
      by simpa [esH, esUp, es, liftSecondEv, Ev.lift, Told.lift, Asked.lift] using hDef.upper,
      by simpa [esH, esUp, es, liftSecondEv, Ev.lift, Told.lift, Asked.lift] using hDef.resolving,
      by simpa [esH, esUp, es, liftSecondEv, Ev.lift, Told.lift, Asked.lift] using hDef.failed⟩

theorem outerChainInvAtLinkStage_upper_second_call
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} {targetClock now : U64}
    {s : Layers} {q : UdpLayerTop.UdpPullCall} {x : UdpLayerTop.UdpPullAnswer}
    {u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    (inv : OuterChainInvAtLinkStage bundle linkLaws targetClock s)
    (adm : (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
      (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst)).admits s.upper.second q)
    (call : (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
      (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst)).call s.upper.second now q = ok (x, u')) :
    OuterChainInvAtLinkStage bundle linkLaws targetClock
      { s with upper := { s.upper with second := u' } } := by
  obtain ⟨_, chain⟩ := inv
  refine chainInv_upper_second_call (q := q) (x := x) chain ?_
  rintro h ⟨_, live⟩
  obtain ⟨_, _, _, actual, after, _, _⟩ := bundle.m₄.call now q adm live
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (call.symm.trans actual)
  exact ⟨_, after⟩


end NativeSyncSteps

#print axioms native_socket_sync_rows_and_component_history
#print axioms stagedOuter_stack_configure
#print axioms stagedOuter_set_acquiring4
#print axioms stagedOuter_sync_sockets_slow_atomic
#print axioms outerChainInvAtLinkStage_upper_first_call
#print axioms outerChainInvAtLinkStage_upper_second_call

end StackGlue.Poll
