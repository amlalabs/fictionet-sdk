import NetProofs.Lemmas.TopCore.Meets

/-! # `NetTopCore`: whole-stack safety and timeliness, open TCP API -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open scoped TcpLayerTop

set_option autoImplicit false

namespace NetTopCore

variable {R MB : Usize}


/-! ## 6. Open-API initialization bundle & parameterized theorems -/

/-- Open-API initialization bundle connecting `netStackNew`, `Tcp.new` on the
TCP key `key` followed by the cookie key's installation when there is one
(`TcpLayerTopStart.InstallsCookieKey`; with the inputs of
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`), and `Udp.new`. -/
structure NetOpenStackInit {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (mtu : Usize)
    (loopback : Bool)
    (sources : fictionet_layer_link.Sources)
    (st : Stack R MB)
    (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful
      tmem.coreconvertAsRefSelf_BufferSliceU8Inst
      tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful
      tmem.coreconvertAsRefSelf_RunsSliceRunInst
      tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful
      tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful
      tmem.coreconvertAsRefSelf_OwedSliceOwedInst
      tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config)
    (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD) : Prop where
  stack_new : netStackNew R MB medium address mtu loopback sources = ok (some st)
  mtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val
  tcp_new : ∃ fresh, fictionet_layer_tcp.Tcp.new tmem tcfg tarenas key = ok (some fresh) ∧
    TcpLayerTopStart.InstallsCookieKey tmem fresh tcp₀ cookieKey
  udp_meta_lawful : Machines.Storage.SliceLawful
    umem.coreconvertAsRefSelf_MetaSliceMetaInst
    umem.coreconvertAsMutSelf_MetaSliceMetaInst
  udp_payload_lawful : Machines.Storage.SliceLawful
    umem.coreconvertAsRefSelf_PayloadSliceU8Inst
    umem.coreconvertAsMutSelf_PayloadSliceU8Inst
  udp_rows_lawful : Machines.Storage.RowsLawful
    umem.fictionet_corelayerRowsSelf_RowsSocketInst
  udp_new : fictionet_layer_udp.Udp.new umem ucfg uhost uarenas = ok (some udp₀)

/-- Parameterized open-API whole-stack safety theorem (`net_meets_rfc_open_of_link`). -/
theorem net_meets_rfc_open_of_link {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources) (st : Stack R MB)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_BufferSliceU8Inst tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_RunsSliceRunInst tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_OwedSliceOwedInst tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config) (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig) (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD)
    (hinit : NetOpenStackInit medium address mtu loopback sources st key cookieKey tmem tBuf tRuns tRows tOwed tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧
      Machines.Calls.StackMeetsRfc netRouted netLinkTakes (netIpTakes R MB)
        (netTcpTakes tmem) (netUdpTakes umem)
        netLinkApi (netIpApi R MB) (netTcpOpenApi tmem) (netUdpApi umem)
        (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
        (netIpRfc mtu loopback) RfcFormIpReading.ipReading
        (TcpProtoSpec.HostCalls.tcpHostForm tcfg.receive_bytes key (tcpCookieTags cookieKey))
        TcpProtoSpec.HostCalls.tcpReading
        (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
        (_root_.Link.Calls.linkMaxFrameFor (UScalar.cast .U32 mtu)) RfcFormIpReading.ipMaxPacketLen
        TcpProtoSpec.maxIpPayload Udp.maxLength
        (fun _ _ => True) (fun _ _ => True) Udp.Host.udpBack
        (fun _ _ => True) (fun _ _ => True) Rel
        (_root_.Link.Calls.linkSizedDownFor (UScalar.cast .U32 mtu)) _root_.Link.Calls.linkSized
        (fun rq n => n = rq.payload.val) (fun _ _ => True) (fun _ _ => True) := by
  obtain ⟨⟨larenas, _, hlink_new⟩, limits, ip_built, _, hip_build, hip_eq⟩ :=
    net_stack_new_parts medium address mtu loopback sources st hinit.mtu_lo hinit.stack_new
  obtain ⟨Rel₁, start₁, m₁⟩ :=
    hlink fictionet_layer_link.memory.Config.DEFAULT larenas medium address sources
      (UScalar.cast .U32 mtu) st.link hlink_new
  have hrouters : _root_.Link.Calls.linkRouterPlaces
      LinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst larenas.routers6 =
      fictionet_layer_link.nd.ROUTERS6.val := by
    change max 2 larenas.routers6.to_slice.val.length = fictionet_layer_link.nd.ROUTERS6.val
    simp [Std.Array.val_to_slice, larenas.routers6.property, fictionet_layer_link.nd.ROUTERS6]
  rw [hrouters] at m₁
  obtain ⟨Rel₂, start₂, m₂⟩ :=
    IpLayerTop.ip_meets_rfc_with_changes (IpMem R MB)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (stackIpConfig mtu loopback) limits (stackIpArenas R MB)
      (emptySlice _) (emptySlice _) (emptySlice _) (emptySlice _)
      ip_built hip_build 1#u64
  rw [← hip_eq] at start₂
  have m₂' : Machines.Calls.MeetsRfc (netIpTakes R MB) (netIpApi R MB)
      (netIpRfc mtu loopback) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      (fun _ _ => True) (Machines.Calls.pairBack Udp.Host.udpBack) Rel₂
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized := by
    rw [← ipBackUp_eq_pairBack]
    exact m₂
  obtain ⟨fresh, tcpNew, installed⟩ := hinit.tcp_new
  obtain ⟨Rel₃, start₃, m₃_raw, -⟩ :=
    TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged (cookieKey := cookieKey)
      tmem tBuf tRuns tRows tOwed tcfg tarenas key fresh tcpNew tcp₀ installed
  have m₃ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    m₃_raw max_payload_le_usize_max_tcp tcpReading_unit_sized
  obtain ⟨Rel₄, start₄, m₄_raw⟩ :=
    UdpLayerTop.udp_meets_rfc umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  have m₄ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    m₄_raw max_payload_le_usize_max_udp udpReading_unit_sized
  exact Machines.Calls.stack_meets_rfc
    m₁ m₂' m₃ m₄
    (fun s rq hd _ heq => IpLayerPads.pads_nothing (IpMem R MB) s rq hd trivial heq)
    (fun s rq hd _ heq => TcpLayerTop.pads_nothing tmem s rq hd trivial heq)
    (fun _ rq _ _ _ => nomatch rq)
    routed_up_total
    (stack_bounds_fit (UScalar.cast .U32 mtu)
      (LinkEffect.link_new_device_mtu LinkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium address sources (UScalar.cast .U32 mtu) st.link hlink_new).2)
    start₁ start₂ start₃ start₄

/-- Parameterized open-API driven-run timeliness theorem (`net_on_time_open_of_link`). -/
theorem net_on_time_open_of_link {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources) (st : Stack R MB)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_BufferSliceU8Inst tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_RunsSliceRunInst tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_OwedSliceOwedInst tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config) (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig) (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD)
    (hinit : NetOpenStackInit medium address mtu loopback sources st key cookieKey tmem tBuf tRuns tRows tOwed tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀)
    {T : Nat} {s} {D : List Nat}
    (run : Machines.Calls.DrivenReach
      (Machines.Calls.stackT netRouted netLinkTakes (netIpTakes R MB) (netTcpTakes tmem) (netUdpTakes umem))
      (Machines.Calls.stackApi (netTcpOpenApi tmem) (netUdpApi umem))
      (Machines.Calls.pairBackUp (fun _ _ => True) (fun _ _ => True))
      (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True))
      (Machines.Calls.stackInside netRouted netLinkTakes (netIpTakes R MB) (netTcpTakes tmem) (netUdpTakes umem))
      (netStackOf st tcp₀ udp₀) T s D) :
    StackOnTime netRouted
      (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
      (netIpRfc mtu loopback) RfcFormIpReading.ipReading
      (TcpProtoSpec.HostCalls.tcpHostForm tcfg.receive_bytes key (tcpCookieTags cookieKey))
      TcpProtoSpec.HostCalls.tcpReading
      (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
      s T D := by
  obtain ⟨Rel, hstart, hm⟩ :=
    net_meets_rfc_open_of_link hlink medium address mtu loopback sources st key cookieKey tmem tBuf tRuns tRows tOwed
      tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀ hinit
  obtain ⟨Rel₄, start₄, m₄⟩ :=
    UdpLayerTop.udp_meets_rfc umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  exact stackOnTime_of_stackMeetsRfc hm hstart
    (_root_.Link.Calls.rfc_recoverable_empty _)
    (IpLayerTop.ip_recoverable_empty _ _)
    TcpProtoSpec.HostCalls.tcp_recoverable_empty
    (udp_recoverable_of_meetsRfc m₄ start₄)
    run

end NetTopCore
