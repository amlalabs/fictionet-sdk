import StackProofs.Top.Glue.PollConfiguredNativeEgress
import StackProofs.Top.Glue.PollConfiguredClosingHistory
import StackProofs.Top.Glue.PollConfiguredBundleOfNew
import StackProofs.Top.Glue.PollConfiguredEthernetHooks
import StackProofs.Top.Glue.PollMultiPoll

/-! # Native admitted configuration composition and multi-poll headline

Assembles the full configured multi-poll sequence theorem from `InterfaceOf.new`
and `SocketSet.new` using only `NativeConfigBatchLaws` — eliminating the
unrestricted `LinkRoutesStep`, `IpRoutesStep`, `UdpSyncStep`, `clockAligned`,
and global `extract` premises from the public theorem:
1. `NativeAdmittedPollLive`: per-poll invariant carrying `OuterChainInv bundle`,
   `LowerStackReady`, `last_now ≤ facade.MAX_INSTANT_MS`, `PrefixUdp.socketReady`,
   and fixed-MTU context (`allowTcp = false → s.cx.device_ip_mtu = deviceMtu`).
2. `native_admitted_poll_step`: preserves `NativeAdmittedPollLive` and extends
   `PollReach (openPollAddressedConfigApi ...)` across one full `InterfaceOf.poll`
   (`poll_before_egress_native_admitted` → `egress_loop_native_admitted_recovers`
   → local `finish_egress_poll` sweep).
3. `poll_sequence_native_admitted_headline_of_new`: exact multi-poll sequence
   headline producing `dev' = dev`, `PollSequenceTraces`, `PollLiveStateByRows`,
   `LayerStatesLive bundle final`, and the full four-layer composed RFC
   conclusion (`Rel₁..Rel₄`, `Machines.Calls.Joined`, `JoinedPairRecorded`).
4. `poll_sequence_native_admitted_headline_of_init_seed`: direct adapter for
   arbitrary-`now` constructor seeds (`ConfiguredInitSeed`).
5. `configured_ethernet_native_hooks_of_outerChainInv`: local Ethernet hooks
   requiring only `OuterChainInv` at the poll start (zero global `extract`).
6. `stagedUdpSyncBatchStep_of_configured_return`: direct adapter from
   `sync_sockets_slow_udp_configured_return` to `StagedUdpSyncBatchStep`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (RunWithConfig UdpConfiguredEvent UdpPullHistoryItem cfgWithLive projectUdpHistory)
open UdpLayerSim (Cfg CfgOk sendFactsOf)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open LinkLayerForm

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeAdmissionHeadline

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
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

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr

private abbrev BoundedReady (R MB : Usize) (stack : Stack R MB) : Prop :=
  LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS

/-- Per-poll live state for native admitted configuration composition: carries
`OuterChainInv bundle joined` directly alongside bounded native readiness,
UDP socket readiness, and fixed-MTU context when `allowTcp = false`. -/
abbrev NativeAdmittedPollLive
    {bundleInitial : Layers} {deviceMtu : U32}
    (bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial)
    (allowTcp : Bool)
    (s : iface.InterfaceOf R MB) (ss : Socks) (_ : Control) (joined : Layers) : Prop :=
  WithPollContext allowTcp (s.cx.device_ip_mtu = deviceMtu)
    (PrefixUdp.socketReady udp ss ∧ BoundedReady R MB s.stack ∧ OuterChainInv bundle joined)

/-- Package the native admitted prefix and recovering egress loop as
`PollEgressReceiptsOf`, ready for `pollLiveStateByRows_step_of_native_closing`
and `finish_egress_poll_preserves_layerStatesLive`. -/
def PollEgressReceiptsOf.of_native_admitted
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hooks : ∀ {st : State} {ts : time.Instant} {input : Input} {ctrl : Control} {j : Layers},
      RelatedByRows TcpRows st.ifaceState st.sockets ctrl j →
      OuterChainInv bundle j →
      pollBeforeEgress driver tcp udp st ts = ok input →
      TcpActiveNetworkHooks driver input.now tcp udp input.isIp bundle (BoundedReady R MB) ∧
      UdpActiveNetworkHooks driver input.now bundle input.isIp (BoundedReady R MB)) :
    PollEgressReceiptsOf driver tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      initial (NativeAdmittedPollLive (deviceMtu := deviceMtu) bundle allowTcp) where
  egressPrefixLive := fun _ _ _ point =>
    PrefixUdp.socketReady udp point.concrete.sockets ∧
    BoundedReady R MB point.concrete.ifaceState.stack ∧
    StagedOuter bundle laws.linkLaws point.concrete.ifaceState.stack point.joined
  egressLive := fun _ _ _ point =>
    PrefixUdp.socketReady udp point.concrete.sockets ∧
    BoundedReady R MB point.concrete.ifaceState.stack ∧
    OuterChainInv bundle point.joined
  prefixByRows := by
    intro start timestamp control joined input stateInv prepared
    obtain ⟨hUdpRdy0, hBnd0, hOuter0⟩ := WithPollContext.ready stateInv.startLive
    obtain ⟨_, controlEntry, joinedEntry, _, _, hEntryReach, hEntry, hEntryReady, hEntryStaged⟩ :=
      poll_before_egress_native_admitted laws tcpRows udpRows entries stateInv.prior stateInv.related
        hBnd0.1 hUdpRdy0 ⟨stateInv.lastNowLeMax, stateInv.clockMicros, stateInv.linkDue⟩
        stateInv.quiet (WithPollContext.context stateInv.startLive) hOuter0 prepared
    exact ⟨controlEntry, joinedEntry, hEntryReach, hEntry.live.1, hEntry.ifaceInv,
      ⟨hEntry.live.2, ⟨hEntryReady, hEntry.ifaceInv.lastNowLeMax⟩, hEntryStaged⟩,
      hEntry.pathNoticesEmpty⟩
  egressHistory := by
    intro start out timestamp input control controlEntry joined joinedEntry changed stateInv
      prepared hEntryReach hEntryRel ⟨hUdpRdy, hBnd, hStaged⟩ egressRun
    obtain ⟨_, _, hOuter0⟩ := WithPollContext.ready stateInv.startLive
    obtain ⟨tcpHooks, udpHooks⟩ := hooks stateInv.related hOuter0 prepared
    obtain ⟨midPt, tx, hMidConc, hMidReach, hTxMid, hMidRel, hMidUdpRdy, hMidReady, hMidLastMax, hMidOuter⟩ :=
      egress_loop_native_admitted_recovers (start := ⟨input.state, controlEntry, joinedEntry⟩)
        laws tcpRows udpRows tcpHooks udpHooks hEntryReach hEntryRel hUdpRdy hBnd.1 hBnd.2
        ((poll_before_egress_settles prepared).1 ▸ WithPollContext.context stateInv.startLive) hStaged egressRun
    exact ⟨midPt, tx, hMidConc, hMidReach, hTxMid, hMidRel, hMidUdpRdy, ⟨hMidReady, hMidLastMax⟩, hMidOuter⟩
  egressTooBigQuiet := fun run quiet _ => egress_loop_keeps_empty_notices run quiet

/-- Single native `InterfaceOf.poll` preservation over `NativeAdmittedPollLive`
using `pollLiveStateByRows_step_of_native_closing` and
`finish_egress_poll_preserves_layerStatesLive` (zero global `extract`). -/
theorem native_admitted_poll_step
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {start out : State} {control : Control} {timestamp : time.Instant} {answer : iface.PollResult}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hooks : ∀ {st : State} {ts : time.Instant} {input : Input} {ctrl : Control} {j : Layers},
      RelatedByRows TcpRows st.ifaceState st.sockets ctrl j →
      OuterChainInv bundle j →
      pollBeforeEgress driver tcp udp st ts = ok input →
      TcpActiveNetworkHooks driver input.now tcp udp input.isIp bundle (BoundedReady R MB) ∧
      UdpActiveNetworkHooks driver input.now bundle input.isIp (BoundedReady R MB))
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (NativeAdmittedPollLive (deviceMtu := deviceMtu) bundle allowTcp) initial
      start.ifaceState start.sockets control joined)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (NativeAdmittedPollLive (deviceMtu := deviceMtu) bundle allowTcp) initial
        out.ifaceState out.sockets controlOut final ∧
      LayerStatesLive bundle final := by
  have hStep := pollLiveStateByRows_step_of_native_closing
    (api := openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
    (live := NativeAdmittedPollLive (deviceMtu := deviceMtu) bundle allowTcp)
    (rfc := LayerStatesLive bundle)
    tcpRows
    (PollEgressReceiptsOf.of_native_admitted (bundle := bundle) laws tcpRows udpRows entries hooks)
    (fun startLive context ⟨hMidUdpRdy, hMidBnd, hMidOuter⟩ hMidRel hMidReach hSweep hIface _ => by
      obtain ⟨final, hFinalReach, _, hFinalRel, hBook, hFinalLive⟩ :=
        finish_egress_poll_preserves_layerStatesLive (deviceMtu := deviceMtu)
          (udpApi := UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
          (bundle := bundle) tcpRows (fun r => with_addressed_config_api r allowTcp)
          hMidReach hMidRel (layerStatesLive_of_outerChainInv hMidOuter) hSweep hIface
      refine ⟨final, hFinalReach, hFinalRel, ?_⟩
      refine WithPollContext.intro_parts ⟨?_, ?_, hFinalLive.outerInv⟩ (fun disabled => by
        rw [context]; exact WithPollContext.context startLive disabled)
      · unfold PrefixUdp.socketReady at hMidUdpRdy ⊢
        rw [hBook.udpKept]; exact hMidUdpRdy
      · rw [← hIface]; exact hMidBnd)
    (fun live => layerStatesLive_of_outerChainInv (WithPollContext.ready live.startLive).2.2)
    stateInv returned
  exact hStep

/-- Configured multi-poll sequence headline from `InterfaceOf.new` and
`SocketSet.new` using ONLY `NativeConfigBatchLaws`: eliminates the unrestricted
`LinkRoutesStep`, `IpRoutesStep`, `UdpSyncStep`, `clockAligned`, and global
`extract` premises while preserving the full four-layer composed RFC conclusion. -/
theorem poll_sequence_native_admitted_headline_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {allowTcp : Bool}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)} {bundleInitial : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (startMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (hooks : ∀ {st : State} {ts : time.Instant} {input : Input} {ctrl : Control} {j : Layers},
      RelatedByRows TcpRows st.ifaceState st.sockets ctrl j →
      OuterChainInv bundle j →
      pollBeforeEgress driver tcp udp st ts = ok input →
      TcpActiveNetworkHooks driver input.now tcp udp input.isIp bundle (BoundedReady R MB) ∧
      UdpActiveNetworkHooks driver input.now bundle input.isIp (BoundedReady R MB))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out)
    (seed : OuterChainInv bundle (joinedView s ss initControl) := by
      exact (layerStatesLive_start (bundle := bundle)).outerInv) :
    ∃ control final,
      dev' = dev ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (NativeAdmittedPollLive (deviceMtu := deviceMtu) bundle allowTcp)
        (joinedView s ss initControl) out.ifaceState out.sockets control final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hInitNet := configured_bounded_network_live_of_iface_new (bundle := bundle) ifaceNew
    (layerStatesLive_of_outerChainInv seed)
  have hSocks := initial_sockets_of_new tcpRows udpRows startTcp installed onDevice startUdp sockNew
  have hUdpRdy : PrefixUdp.socketReady udp ss := ⟨hSocks.udpCount, hSocks.udpNoNamed⟩
  obtain ⟨hDev, _, hInitByRows, _, _, _⟩ :=
    pollLiveState_of_new (api := openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (live := NativeAdmittedPollLive (deviceMtu := deviceMtu) bundle allowTcp)
      tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew
      (WithPollContext.intro_parts ⟨hUdpRdy, hInitNet.2, seed⟩ startMtu)
  obtain ⟨controlOut, final, hTraces, hOutInv, hFinalLive⟩ :=
    poll_sequence_step_induction_of_local
      (step := fun inv step => by
        obtain ⟨ctrl', j', tr, inv', _⟩ :=
          native_admitted_poll_step laws tcpRows udpRows entries hooks inv step
        exact ⟨ctrl', j', tr, inv'⟩)
      (headline := fun inv => layerStatesLive_of_outerChainInv (WithPollContext.ready inv.startLive).2.2)
      seq hInitByRows
  exact ⟨controlOut, final, hDev, hTraces, hOutInv, hFinalLive, hFinalLive.unpacked⟩

/-- Local Ethernet active hooks directly from `OuterChainInv bundle joined`
(zero global `extract` premise). -/
theorem configured_ethernet_native_hooks_of_outerChainInv
    {linkCfg : _root_.Link.Calls.Config}
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {bundleInitial joined : Layers} {start : State} {control : Control}
    {timestamp : time.Instant} {input : Input}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      (linkConfigRfc linkCfg) _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      bk₁ (Unlimited (LinkConfigRel linkCfg)) sz₁ sz₁d
      r₂ rd₂ RfcFormIpReading.ipMaxPacketLen bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg deviceMtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄ Udp.maxLength Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (exactTx : ExactTxGrant driver input.now)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (outer : OuterChainInv bundle joined)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    TcpActiveNetworkHooks driver input.now tcp udp input.isIp bundle (BoundedReady R MB) ∧
    UdpActiveNetworkHooks driver input.now bundle input.isIp (BoundedReady R MB) := by
  have ethernet : ∀ {link log history}, Unlimited (LinkConfigRel linkCfg) link log history → link.medium = .Ethernet := by
    rintro _ _ _ ⟨⟨_, body⟩, -⟩; exact body.inv.medium
  obtain ⟨_, _, _, _, _, _, _, _, _, linkLive, _⟩ := (layerStatesLive_of_outerChainInv outer).unpacked
  have startMedium : start.ifaceState.stack.link.medium = .Ethernet := by
    rw [← show joined.lower.lower.medium = start.ifaceState.stack.link.medium from
      congrArg (fun l : Layers => l.lower.lower.medium) related.2]
    exact ethernet linkLive
  have inputEthernet : input.isIp = false := by
    rw [(pollBeforeEgress_medium_and_isIp run).2.1, startMedium]; rfl
  have noBare : input.isIp = true → False := fun bare => Bool.false_ne_true (inputEthernet.symm.trans bare)
  have medium : ∀ {link log history}, Unlimited (LinkConfigRel linkCfg) link log history →
      link.medium = if input.isIp then .Ip else .Ethernet := by
    intro link log history rel; rw [inputEthernet]; exact ethernet rel
  exact
    ⟨{ rowsLaw := tcpRows, exactTx
       tcpRowsRel := fun rows rel => openResolutionRelWithSettle_of_rowsAgree rows rel
       linkMedium := medium
       ipPayloadFits := fun bare => (noBare bare).elim
       coherent := fun _ live => linkCoherent_of_linkConfigRel live.1
       bareIpFits := fun bare => (noBare bare).elim
       bareLinkClock := fun bare => (noBare bare).elim
       toLowerReady := fun ready => ready.1
       linkBound := configured_linkBound deviceMtu
       tcpMaxPayload := configured_tcpMaxPayload
       ipHeaderBound := configured_ipHeaderBound },
     { tcpRows, udpRows, exactTx
       linkMedium := medium
       ipPayloadFits := fun bare => (noBare bare).elim
       coherent := fun _ live => linkCoherent_of_linkConfigRel live.1
       bareIpFits := fun bare => (noBare bare).elim
       bareLinkClock := fun bare => (noBare bare).elim
       toLowerReady := fun ready => ready.1
       frameBound := configured_udp_frameBound
       ipHeaderBound := configured_ipHeaderBound }⟩

/-- Constructor-seed headline specialization: feeds `ConfiguredInitSeed` directly
into `poll_sequence_native_admitted_headline_of_new` at fixed `s.cx.device_ip_mtu`
(`allowTcp = false`), with zero `LinkRoutesStep`, `IpRoutesStep`, `UdpSyncStep`,
`TcpSyncStep`, `clockAligned`, or global `extract` premises. -/
theorem poll_sequence_native_admitted_headline_of_init_seed
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)}
    {link0 : StackDriven.LinkState}
    {linkPack : LinkBundlePack link0 s.cx.device_ip_mtu E₁}
    {ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu E₂}
    {udpPack : UdpBundlePack UdpMem ss.udp.udp E₄}
    (initSeed : ConfiguredInitSeed R MB tcp udp tcpLaws tcpCfg tcpKey cookieKey
      dev dev' s ss link0 linkPack ipPack udpPack)
    (laws : NativeConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false
      linkPack.Rel₁ ipPack.Rel₂
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (hooks : ∀ {st : State} {ts : time.Instant} {input : Input} {ctrl : Control} {j : Layers},
      RelatedByRows TcpRows st.ifaceState st.sockets ctrl j →
      OuterChainInv initSeed.bundle j →
      pollBeforeEgress driver tcp udp st ts = ok input →
      TcpActiveNetworkHooks driver input.now tcp udp input.isIp initSeed.bundle (BoundedReady R MB) ∧
      UdpActiveNetworkHooks driver input.now initSeed.bundle input.isIp (BoundedReady R MB))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ control final,
      dev' = dev ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (NativeAdmittedPollLive (deviceMtu := s.cx.device_ip_mtu) initSeed.bundle false)
        (joinedView s ss initControl) out.ifaceState out.sockets control final ∧
      LayerStatesLive initSeed.bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        linkPack.Rel₁ final.lower.lower g₁ h₁ ∧
        ipPack.Rel₂ final.lower.upper g₂ h₂ ∧
        TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu
          final.upper.first g₃ h₃ ∧
        udpPack.Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined linkPack.r₁ _root_.Link.Calls.linkReading ipPack.r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer ipPack.r₂ RfcFormIpReading.ipReading
          (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
          TcpLayerTopJoin.tcpReadingWithSettle udpPack.r₄ UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  poll_sequence_native_admitted_headline_of_new (bundle := initSeed.bundle)
    laws tcpRows udpRows entries ifaceNew startTcp installed onDevice startUdp sockNew
    (fun _ => rfl) hooks seq initSeed.seedOuter

/-- Direct `StagedUdpSyncBatchStep` adapter from `sync_sockets_slow_udp_configured_return`
for any steady-state configured UDP relation carrying `UdpConfiguredRel`,
`UdpSizeNormalBody`, and `ReportSlotSound`. -/
theorem stagedUdpSyncBatchStep_of_configured_return
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hM : SliceLawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful UdpRows)
    (admitSync : ∀ {s : iface.InterfaceOf R MB} {ss : Socks} {l : List UdpConfiguredEvent}
      {h : List UdpPullHistoryItem} {before : RunWithConfig}
      {tagged : List (Usize × Udp.Host.PendingSend)},
      LowerStackReady s.stack → PrefixUdp.socketReady udp ss →
      UdpConfiguredRel UdpMem c₀ facts₀ n ss.udp.udp l h before tagged →
      UdpSizeNormalBody UdpMem (cfgWithLive c₀ before.live) ss.udp.udp before.res (ups (projectUdpHistory h)) n tagged →
      before.res.ReportSlotSound →
      ∃ targetAddrs : UdpEffect.AddressLists,
        (∀ addrs, udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs →
          UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs targetAddrs) ∧
        CfgOk { cfgWithLive c₀ before.live with
          s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs,
          s6 := s.stack.sources.2, addrs := targetAddrs } ∧
        QueueSourcesCompatible { cfgWithLive c₀ before.live with
          s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs,
          s6 := s.stack.sources.2, addrs := targetAddrs } before.res.udp) :
    StagedUdpSyncBatchStep (R := R) (MB := MB) tcp udp
      (fun u l h => ∃ q tagged,
        UdpConfiguredRel UdpMem c₀ facts₀ n u l h q tagged ∧
        UdpSizeNormalBody UdpMem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n tagged ∧
        q.res.ReportSlotSound) := by
  intro s ss ss' h₄ hReady hUdpRdy ⟨l, q, tagged, hRel, hMode, hSound⟩ hRun
  obtain ⟨targetAddrs, hReads, hOk, hCompat⟩ := admitSync hReady hUdpRdy hRel hMode hSound
  obtain ⟨es, hRel', hBody', _⟩ :=
    sync_sockets_slow_udp_configured_return hM hRows hRel hMode hReads hOk hCompat initControl hRun
  exact ⟨l ++ es, _, tagged, hRel', hBody', hSound⟩

end NativeAdmissionHeadline

#print axioms PollEgressReceiptsOf.of_native_admitted
#print axioms native_admitted_poll_step
#print axioms poll_sequence_native_admitted_headline_of_new
#print axioms configured_ethernet_native_hooks_of_outerChainInv
#print axioms poll_sequence_native_admitted_headline_of_init_seed
#print axioms stagedUdpSyncBatchStep_of_configured_return

end StackGlue.Poll
