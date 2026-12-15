import StackProofs.Top.Glue.PollDeviceGrantTrim
import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollConfiguredSequenceHeadline

/-! # Device transmit grant history at the public configured poll headline

Connects the documented `Device::transmit` contract (`stack/src/device.rs`) and
the concrete storage-slicing pattern of `net/src/phy.rs`'s `Loopback` and
`FixedLoopback` adapters directly to `ExactTxGrant`, `PollSequenceTraces`, and
the configured multi-poll headline without an unproved caller `ExactTxGrant`
premise.

Also provides the general used-extent configured multi-poll headline
(`poll_sequence_bounded_configured_network_of_new_grant`) that holds for every
native-supported `Device` grant (`len ≤ buf.len`, including larger grants
accepted by `iface::egress::lent`), eliminating `ExactTxGrant` at the headline
while preserving the exact native return, emitted byte evidence, and four-layer
composed RFC conclusion. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open StackEffect.Tx (ipMem)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Documented `Device` contract and concrete driver storage specs -/

section DocumentedDeviceContract

variable {D : Type}

/-- Documented `Device::transmit` contract (`stack/src/device.rs`): whenever
`transmit` grants storage (`some buf`), it lends an exact `len`-octet slice
(`buf = grantUsedPrefix storage len enough` for backing storage `storage`). -/
def ExactSliceGrantContract (driver : device.Device D) (now : time.Instant) : Prop :=
  ∀ dev len buf back,
    driver.transmit dev now len = ok (some buf, back) →
    ∃ (storage : Slice U8) (enough : len ≤ storage.len),
      buf = grantUsedPrefix storage len enough

/-- Backing-storage contract matching `Loopback::transmit` (`net/src/phy.rs`):
the growable backing buffer holds at least `len` octets and `transmit` returns
its exact `len`-octet prefix (`self.out.get_mut(..len)`). -/
structure LoopbackStorageSpec (driver : device.Device D) : Type where
  backing : D → Usize → Slice U8
  backingFits : ∀ dev ts len buf back,
    driver.transmit dev ts len = ok (some buf, back) →
    len ≤ (backing dev len).len
  exactSlice : ∀ dev ts len buf back
    (h : driver.transmit dev ts len = ok (some buf, back)),
    buf = grantUsedPrefix (backing dev len) len (backingFits dev ts len buf back h)

/-- Fixed-ring slot contract matching `FixedLoopback::transmit` (`net/src/phy.rs`):
each slot holds `mtu` octets, `transmit` returns `none` when full, and any
granted frame fits in the slot (`len ≤ mtu`) and lends its exact `len`-octet
prefix (`&mut self.slots[tail][..len]`). -/
structure FixedLoopbackStorageSpec (driver : device.Device D) (mtu : Usize) : Type where
  slot : D → Slice U8
  slotLen : ∀ dev, (slot dev).len = mtu
  fitsMtu : ∀ dev ts len buf back,
    driver.transmit dev ts len = ok (some buf, back) →
    len ≤ mtu
  exactSlice : ∀ dev ts len buf back
    (h : driver.transmit dev ts len = ok (some buf, back)),
    buf = grantUsedPrefix (slot dev) len
      ((slotLen dev).symm ▸ fitsMtu dev ts len buf back h)

/-- Every driver obeying `ExactSliceGrantContract` satisfies `ExactTxGrant`. -/
theorem exactTxGrant_of_exactSliceGrantContract {driver : device.Device D} {now : time.Instant}
    (contract : ExactSliceGrantContract driver now) :
    ExactTxGrant driver now := by
  intro dev len buf back hTx _
  obtain ⟨storage, enough, rfl⟩ := contract dev len buf back hTx
  exact grantUsedPrefix_len storage len enough

/-- Every driver obeying `ExactSliceGrantContract` satisfies `DeviceTransmitExact`. -/
theorem deviceTransmitExact_of_exactSliceGrantContract {driver : device.Device D}
    {dev : D} {now : time.Instant}
    (contract : ExactSliceGrantContract driver now) :
    DeviceTransmitExact driver dev now :=
  deviceTransmitExact_of_exactTxGrant dev (exactTxGrant_of_exactSliceGrantContract contract)

/-- `LoopbackStorageSpec` discharges `ExactSliceGrantContract` and `ExactTxGrant`
at every timestamp. -/
theorem exactSliceGrantContract_of_loopback {driver : device.Device D}
    (spec : LoopbackStorageSpec driver) (now : time.Instant) :
    ExactSliceGrantContract driver now :=
  fun dev len buf back hTx =>
    ⟨spec.backing dev len, spec.backingFits dev now len buf back hTx,
      spec.exactSlice dev now len buf back hTx⟩

theorem exactTxGrant_of_loopback {driver : device.Device D}
    (spec : LoopbackStorageSpec driver) (now : time.Instant) :
    ExactTxGrant driver now :=
  exactTxGrant_of_exactSliceGrantContract (exactSliceGrantContract_of_loopback spec now)

/-- `FixedLoopbackStorageSpec` discharges `ExactSliceGrantContract` and
`ExactTxGrant` at every timestamp. -/
theorem exactSliceGrantContract_of_fixedLoopback {driver : device.Device D} {mtu : Usize}
    (spec : FixedLoopbackStorageSpec driver mtu) (now : time.Instant) :
    ExactSliceGrantContract driver now :=
  fun dev len buf back hTx =>
    ⟨spec.slot dev, (spec.slotLen dev).symm ▸ spec.fitsMtu dev now len buf back hTx,
      spec.exactSlice dev now len buf back hTx⟩

theorem exactTxGrant_of_fixedLoopback {driver : device.Device D} {mtu : Usize}
    (spec : FixedLoopbackStorageSpec driver mtu) (now : time.Instant) :
    ExactTxGrant driver now :=
  exactTxGrant_of_exactSliceGrantContract (exactSliceGrantContract_of_fixedLoopback spec now)

end DocumentedDeviceContract

/-! ## Section 2: Public configured multi-poll headlines eliminating `ExactTxGrant` -/

section ConfiguredGrantHeadlines

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {deviceMtu : U32}
variable {r₁ : Rfc _root_.Link.Calls.Ev B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List _root_.Link.Calls.Ev → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {ipHosts : FictionetSpec.Ip.Host.Whole.Hosts} {ipCfg : fictionet_layer_ip.Config}
variable {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
variable {r₂ : Rfc FictionetSpec.Ip.Host.Whole.Ev B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc TcpLayerTopJoin.TcpSettleEv B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
variable {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
variable {cookieKey : Option TcpCookieKey}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

/-- Full configured multi-poll sequence headline for any `driver` obeying the
documented `ExactSliceGrantContract`: discharges both native active hooks and
`ExactTxGrant` internally and returns exact `PollSequenceTraces`, live state,
and the four-layer composed RFC conclusion. -/
theorem poll_sequence_configured_network_of_new_of_exact_contract
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {allowTcp : Bool}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {calls : List (time.Instant × iface.PollResult)}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ (_root_.Link.Calls.linkMaxFrameFor deviceMtu) bk₁ Rel₁ sz₁ sz₁d
      r₂ rd₂ RfcFormIpReading.ipMaxPacketLen bk₂
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
      (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄ Udp.maxLength Rel₄ al₄ ev₄ (joinedView s ss initControl)}
    {event : Bool → FictionetSpec.Ip.Host.Whole.Ev}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (linkShape : LinkRelShape Rel₁)
    (contract : ∀ ts, ExactSliceGrantContract driver ts)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct))
    (startMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct))
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out)
    (tcpSync : allowTcp = true → TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log,
        TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
          tcpLaws tcpCfg tcpKey cookieKey deviceMtu state log history) := by simp) :
    ∃ control final,
      dev' = dev ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (ConfiguredPollLive udp deviceMtu allowTcp
          (NetworkReadyHistory Rel₁ (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
            (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)))
        (joinedView s ss initControl) out.ifaceState out.sockets control final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct final.lower.upper g₂ h₂ ∧
        TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
          tcpLaws tcpCfg tcpKey cookieKey deviceMtu final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hExtract : ∀ {joined : Joined R MB TM UM B G C O U P Rows Addr},
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (joinedView s ss initControl) joined →
      LayerStatesLive bundle joined :=
    fun run => layerStatesLive_of_reach_configured_transport_with_sync_admission
      acquire tcpSync udpSync linkStep ipStep internalCall run
      (layerStatesLive_start (bundle := bundle)).outerInv
  have hFixedTcp : allowTcp = false → ∀ {state log history},
      TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu state log history →
      state.device_mtu = deviceMtu := by
    intro _ _ _ _ rel
    obtain ⟨_, _, topInv, _, _, _, _⟩ := rel
    exact topInv.clock_inv.device_mtu_eq
  exact poll_sequence_bounded_configured_network_with_sync_admission_of_new
    tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew acquire
    startMtu hFixedTcp udpSync linkStep ipStep internalCall entries
    (fun state run => configured_active_network_hooks_of_live_prefix hExtract ifaceNew rfl rfl
      linkShape tcpRows udpRows (exactTxGrant_of_exactSliceGrantContract (contract _)) state run)
    seq tcpSync

/-- Specialization of `poll_sequence_configured_network_of_new_of_exact_contract`
for `Loopback`-style growable backing storage (`LoopbackStorageSpec`). -/
theorem poll_sequence_configured_network_of_new_of_loopback
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {allowTcp : Bool}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {calls : List (time.Instant × iface.PollResult)}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ (_root_.Link.Calls.linkMaxFrameFor deviceMtu) bk₁ Rel₁ sz₁ sz₁d
      r₂ rd₂ RfcFormIpReading.ipMaxPacketLen bk₂
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
      (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄ Udp.maxLength Rel₄ al₄ ev₄ (joinedView s ss initControl)}
    {event : Bool → FictionetSpec.Ip.Host.Whole.Ev}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (linkShape : LinkRelShape Rel₁)
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct))
    (startMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct))
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out)
    (tcpSync : allowTcp = true → TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log,
        TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
          tcpLaws tcpCfg tcpKey cookieKey deviceMtu state log history) := by simp) :
    ∃ control final,
      dev' = dev ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (ConfiguredPollLive udp deviceMtu allowTcp
          (NetworkReadyHistory Rel₁ (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
            (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)))
        (joinedView s ss initControl) out.ifaceState out.sockets control final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct final.lower.upper g₂ h₂ ∧
        TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
          tcpLaws tcpCfg tcpKey cookieKey deviceMtu final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  poll_sequence_configured_network_of_new_of_exact_contract tcpRows udpRows entries linkShape
    (exactSliceGrantContract_of_loopback loopback) ifaceNew startTcp installed onDevice startUdp
    sockNew acquire startMtu udpSync linkStep ipStep internalCall seq tcpSync

/-- Specialization of `poll_sequence_configured_network_of_new_of_exact_contract`
for `FixedLoopback`-style fixed-ring storage (`FixedLoopbackStorageSpec`). -/
theorem poll_sequence_configured_network_of_new_of_fixed_loopback
    {mtu : Usize}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {allowTcp : Bool}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {calls : List (time.Instant × iface.PollResult)}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ (_root_.Link.Calls.linkMaxFrameFor deviceMtu) bk₁ Rel₁ sz₁ sz₁d
      r₂ rd₂ RfcFormIpReading.ipMaxPacketLen bk₂
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
      (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄ Udp.maxLength Rel₄ al₄ ev₄ (joinedView s ss initControl)}
    {event : Bool → FictionetSpec.Ip.Host.Whole.Ev}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (linkShape : LinkRelShape Rel₁)
    (fixedLoopback : FixedLoopbackStorageSpec driver mtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct))
    (startMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct))
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out)
    (tcpSync : allowTcp = true → TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log,
        TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
          tcpLaws tcpCfg tcpKey cookieKey deviceMtu state log history) := by simp) :
    ∃ control final,
      dev' = dev ∧
      PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (ConfiguredPollLive udp deviceMtu allowTcp
          (NetworkReadyHistory Rel₁ (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
            (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)))
        (joinedView s ss initControl) out.ifaceState out.sockets control final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct final.lower.upper g₂ h₂ ∧
        TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
          tcpLaws tcpCfg tcpKey cookieKey deviceMtu final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  poll_sequence_configured_network_of_new_of_exact_contract tcpRows udpRows entries linkShape
    (exactSliceGrantContract_of_fixedLoopback fixedLoopback) ifaceNew startTcp installed onDevice
    startUdp sockNew acquire startMtu udpSync linkStep ipStep internalCall seq tcpSync

/-- General configured multi-poll sequence headline with zero `ExactTxGrant`
premise (covering every native-supported grant length `len ≤ buf.len`, including
grants larger than the requested length). Preserves the exact native return,
full `GrantPollSequenceTraces` (actual grant, used extent, emitted bytes, and
native writeback), live state, and the four-layer composed RFC conclusion. -/
theorem poll_sequence_bounded_configured_network_of_new_grant
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {allowTcp : Bool}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {calls : List (time.Instant × iface.PollResult)}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ (_root_.Link.Calls.linkMaxFrameFor deviceMtu) bk₁ Rel₁ sz₁ sz₁d
      r₂ rd₂ RfcFormIpReading.ipMaxPacketLen bk₂
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
      (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄ Udp.maxLength Rel₄ al₄ ev₄ (joinedView s ss initControl)}
    {event : Bool → FictionetSpec.Ip.Host.Whole.Ev}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (linkShape : LinkRelShape Rel₁)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct))
    (startMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct))
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out)
    (tcpSync : allowTcp = true → TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log,
        TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
          tcpLaws tcpCfg tcpKey cookieKey deviceMtu state log history) := by simp) :
    ∃ control final,
      dev' = dev ∧
      GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (ConfiguredPollLive udp deviceMtu allowTcp
          (NetworkReadyHistory Rel₁ (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
            (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)))
        (joinedView s ss initControl) out.ifaceState out.sockets control final ∧
      LayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧
        IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct final.lower.upper g₂ h₂ ∧
        TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
          tcpLaws tcpCfg tcpKey cookieKey deviceMtu final.upper.first g₃ h₃ ∧
        Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hExtract : ∀ {joined : Joined R MB TM UM B G C O U P Rows Addr},
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (joinedView s ss initControl) joined →
      LayerStatesLive bundle joined :=
    fun run => layerStatesLive_of_reach_configured_transport_with_sync_admission
      acquire tcpSync udpSync linkStep ipStep internalCall run
      (layerStatesLive_start (bundle := bundle)).outerInv
  have hFixedTcp : allowTcp = false → ∀ {state log history},
      TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu state log history →
      state.device_mtu = deviceMtu := by
    intro _ _ _ _ rel
    obtain ⟨_, _, topInv, _, _, _, _⟩ := rel
    exact topInv.clock_inv.device_mtu_eq
  have hIfaceTrim : iface.InterfaceOf.new R MB (trimmedDriver driver) address linkSources ports dev now =
      ok (some s, dev') := (iface_new_trimmed driver address linkSources ports dev now).trans ifaceNew
  obtain ⟨control, final, devEq, _, state, live, rfc⟩ :=
    poll_sequence_bounded_configured_network_with_sync_admission_of_new (bundle := bundle)
      tcpRows udpRows hIfaceTrim startTcp installed onDevice startUdp sockNew acquire
      startMtu hFixedTcp udpSync linkStep ipStep internalCall entries
      (fun state run => configured_active_network_hooks_of_live_prefix (bundle := bundle) hExtract
        hIfaceTrim rfl rfl linkShape tcpRows udpRows (trimmedDriver_exactTxGrant driver _) state run)
      (pollSequence_trimmed_of_native seq) tcpSync
  exact ⟨control, final, devEq, pollSequence_grant_traces seq, state, live, rfc⟩

end ConfiguredGrantHeadlines

#print axioms exactTxGrant_of_exactSliceGrantContract
#print axioms deviceTransmitExact_of_exactSliceGrantContract
#print axioms exactSliceGrantContract_of_loopback
#print axioms exactTxGrant_of_loopback
#print axioms exactSliceGrantContract_of_fixedLoopback
#print axioms exactTxGrant_of_fixedLoopback
#print axioms poll_sequence_configured_network_of_new_of_exact_contract
#print axioms poll_sequence_configured_network_of_new_of_loopback
#print axioms poll_sequence_configured_network_of_new_of_fixed_loopback
#print axioms poll_sequence_bounded_configured_network_of_new_grant

end StackGlue.Poll
