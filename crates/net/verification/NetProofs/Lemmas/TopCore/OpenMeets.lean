-- OLD: this is not about the code that runs. It is about core's Chain/Pair join. Net::poll runs the join in crates/stack/src. The theorem about the running code is `StackGlue.Poll.public_net_trace_correspondence`; the RFC theorem over it, `net_runs_rfc`, is not proven yet.
import DatagramsInterface.Effect.UpProtocol
import LayerJoin.Effect.LayerDefaults
import NetProofs.Lemmas.TopCore.Meets
import TcpLayer.Top.Join.ResolutionCallbacks
import TcpLayer.Top.Join.ResolutionMeets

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
(`TcpLayerTopStart.InstallsCookieKey`) and the device's IP MTU set on it
(`Tcp.set_device_mtu`, as `Upper::new` does), with the inputs of
`TcpLayerTopJoin.tcp_meets_open_resolution`, and `Udp.new`. -/
structure NetOpenStackInit {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (mtu : Usize)
    (loopback : Bool)
    (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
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
  stack_new : netStackNew R MB medium address mtu loopback sources ipv4Ids = ok (some st)
  mtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val
  tcp_new : ∃ fresh installed, fictionet_layer_tcp.Tcp.new tmem tcfg tarenas key = ok (some fresh) ∧
    TcpLayerTopStart.InstallsCookieKey tmem fresh installed cookieKey ∧
    fictionet_layer_tcp.Tcp.set_device_mtu tmem installed (UScalar.cast .U32 mtu) = ok tcp₀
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
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (st : Stack R MB)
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
    (hinit : NetOpenStackInit medium address mtu loopback sources ipv4Ids st key cookieKey tmem tBuf tRuns tRows tOwed tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧
      Machines.Calls.StackMeetsRfcBelow netRouted netLinkTakes (netIpTakes R MB)
        (netTcpTakes tmem) (netUdpTakes umem)
        (netTell₂ R MB) (netRead₂ tmem umem) netTell₁ (netRead₁ R MB tmem umem)
        netLinkApi (netIpApi R MB) (StackHeadlineJoin.tcpHostApiOn tmem (UScalar.cast .U32 mtu))
        (netUdpApi umem)
        (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
        (netIpRfc mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading
        (TcpLayerTopJoin.openResolutionForm tcfg (UScalar.cast .U32 mtu) key cookieKey)
        TcpProtoSpec.HostCalls.tcpReading
        (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpResolutionReading
        (_root_.Link.Calls.linkMaxFrameFor (UScalar.cast .U32 mtu)) RfcFormIpReading.ipMaxPacketLen
        TcpProtoSpec.maxIpPayload Udp.maxLength
        (fun _ _ => True) (fun _ _ => True) Udp.Host.udpBack
        (fun _ _ => True) (fun _ _ => True)
        StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer (StackTcpHandOff.linkV6Ok (UScalar.cast .U32 mtu))
        Rel
        (_root_.Link.Calls.linkSizedDownFor (UScalar.cast .U32 mtu)) _root_.Link.Calls.linkSized
        (fun rq n => n = rq.payload.val) (fun _ _ => True) (fun _ _ => True)
        (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence (UScalar.cast .U32 mtu)))
        (some Udp.Host.udpArrivalEvidence) true := by
  obtain ⟨⟨larenas, _, hlink_new⟩, limits, ip_built, hlimits, hip_build, hip_eq⟩ :=
    net_stack_new_parts medium address mtu loopback sources ipv4Ids st hinit.mtu_lo hinit.stack_new
  obtain ⟨Rel₁, start₁, m₁, shape₁⟩ :=
    hlink fictionet_layer_link.memory.Config.DEFAULT larenas medium address sources
      (UScalar.cast .U32 mtu) st.link hlink_new
  have hrouters : _root_.Link.Calls.linkRouterPlaces
      LinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst larenas.routers6 =
      fictionet_layer_link.nd.ROUTERS6.val := by
    change max 2 larenas.routers6.to_slice.val.length = fictionet_layer_link.nd.ROUTERS6.val
    simp [Std.Array.val_to_slice, larenas.routers6.property, LinkConstants.routers6_val]
  rw [hrouters] at m₁
  have hmtu := (LinkEffect.link_new_device_mtu LinkMem fictionet_layer_link.memory.Config.DEFAULT
    larenas medium address sources (UScalar.cast .U32 mtu) st.link hlink_new).2
  have hmin := LinkEffect.link_new_device_mtu_min LinkMem fictionet_layer_link.memory.Config.DEFAULT
    larenas medium address sources (UScalar.cast .U32 mtu) st.link hlink_new
  obtain ⟨Rel₂, start₂, m₂, g4, g6, ipEq⟩ :=
    IpLayerTop.ip_meets_rfc_with_changes (IpMem R MB)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (stackIpConfig mtu loopback ipv4Ids.seed) limits (stackIpArenas R MB)
      (emptySlice _) (emptySlice _) (emptySlice _) (emptySlice _)
      ip_built hip_build 1#u64
  rw [← hip_eq] at start₂
  rw [StackDifftest.configuredIpLimits_slots hlimits] at m₂
  have m₂' : Machines.Calls.MeetsRfc (netIpTakes R MB) (netIpApi R MB)
      (netIpRfc mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      (fun _ _ => True) (Machines.Calls.pairBack Udp.Host.udpBack) Rel₂
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true := by
    rw [← ipBackUp_eq_pairBack]
    exact m₂
  obtain ⟨fresh, installed₀, tcpNew, installed, onDevice⟩ := hinit.tcp_new
  have start₃ := TcpLayerTopStart.tcp_new_inv_plus_keyed tmem tBuf tRuns tRows tOwed tcfg
    tarenas key fresh installed₀ tcpNew cookieKey (UScalar.cast .U32 mtu) installed _ onDevice
    (Or.inr ⟨hmin, hmtu⟩)
  let laws : TcpLayerTopInv.TcpStorageLaws tmem := ⟨tBuf, tRuns, tRows, tOwed⟩
  let Rel₃ := TcpLayerTopJoin.OpenResolutionRel tmem laws tcfg key cookieKey (UScalar.cast .U32 mtu)
  have cleared := (TcpLayerTopJoin.RowsUntagged.on_cookie_key
    (TcpLayerTop.RowsUntagged.of_new tRows tcpNew) installed).on_device onDevice
  have openStart := TcpLayerTopJoin.OpenResolutionRel.start start₃ cleared
  have m₃ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    (TcpLayerTopJoin.tcp_meets_open_resolution (settled := fun _ _ => False) (laws := laws) (config := tcfg)
      (key := key) (cookieKey := cookieKey) (deviceMtu := UScalar.cast .U32 mtu))
    max_payload_le_usize_max_tcp tcpReading_unit_sized
  have q₃ := StackTcpQuiet.tcp_learns_quiet_of (mem := tmem) (I := fun s h => ∃ log, Rel₃ s log h)
    (valid := fun _ => True) (fun ⟨log, related⟩ => ⟨log, related.with_too_big none⟩)
    (fun _ _ _ => trivial)
  obtain ⟨c, n, facts, hfacts, sendFacts, -, ⟨q₀, tagged₀, start₄⟩, m₄_raw⟩ :=
    UdpLayerTop.udp_meets_rfc_with_relation umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  subst hfacts
  have m₄ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    m₄_raw max_payload_le_usize_max_udp udpResolutionReading_unit_sized
  have udpRows : UdpLayerSim.RowsOk umem.fictionet_corelayerRowsSelf_RowsSocketInst :=
    let ⟨agree, write, past, noneBack⟩ := hinit.udp_rows_lawful
    ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩
  have q₄ := UdpLayerTop.udp_resolution_learns_quiet (mem := umem) (c := c) (n := n) (valid := fun _ => True)
    (facts := Udp.Host.udpLayerFacts
      (Udp.Host.readOr (fictionet_layer_udp.source4_of umem.AddressListInst uhost.source4 uarenas.addresses)
        uhost.source4)
      uhost.source6 (Udp.Host.readOr ((fun a => a.val) <$> umem.AddressListInst.ipv4 uarenas.addresses) [])
      (Udp.Host.readOr ((fun a => a.val) <$> umem.AddressListInst.ipv6 uarenas.addresses) [])
      uhost.size4_max uhost.size6_max ucfg.payload_bytes uhost.ephemeral_key
      (Udp.Host.udpSlotCount umem.fictionet_corelayerRowsSelf_RowsSocketInst uarenas.rows)
      fictionet_layer_udp.ephemeral_draw)
    (fun _ _ _ _ _ _ _ _ => trivial)
  exact Machines.Calls.stack_meets_rfc_below
    (fun g T => StackIpLessons.ip_lessons (IpMem R MB) (okT := fun now => now = T) (valid := fun _ => True)
      (I := Machines.Calls.Within Rel₂ (netIpRfc mtu loopback ipv4Ids.seed) (Machines.Calls.middles g) T)
      (Machines.Calls.LearnsQuiet.pair
        (StackJoinParts.LearnsQuiet.within q₃ (fun r => r.with_too_big none) _ _ T)
        (StackJoinParts.LearnsQuiet.within q₄ (fun ⟨q, tagged, related, stable⟩ =>
          ⟨q, tagged, { related with sim := by cases related.sim; constructor <;> assumption }, stable⟩) _ _ T))
      (StackIpLessons.ip_told_rec_within (valid := fun _ => True) m₂' (Machines.Calls.middles g) T))
    (fun _ _ => Machines.Calls.JoinLessons.of_stutter
      (StackHeadlineJoin.ipTransportsLearn_stutter (IpMem R MB) tmem umem))
    (fun _ _ => StackHeadlineJoin.transports_calls (IpMem R MB) tmem umem)
    (fun _ _ => StackHeadlineJoin.link_ipTransports_calls (IpMem R MB) tmem umem)
    (fun g T => net_ip_pair_resolution (by subst ipEq; exact fun related => related.take_failed_v6) _ T
      (fun t nonzero related => TcpLayerTopJoin.tcp_resolution_failed_within t nonzero related)
      (fun t _ related => UdpLayerTop.udp_resolution_failed_within udpRows sendFacts t related))
    (fun g T => net_link_resolution shape₁ _ T)
    m₁ m₂' m₃ m₄
    (StackTcpHandOff.link_hands_v6_ok (Rel := Rel₁) _ _ _ _ _ _ _ _ _ (UScalar.cast .U32 mtu)
      (fun _ _ _ r => m₁.kept r))
    (StackTcpHandOff.ip_hands_transport_evidence (Rel := Rel₂) (fun _ _ _ r => IpLayerTop.kept_anyIds4 (m₂'.kept r))
      (UScalar.cast .U32 mtu))
    (fun s pr rq hd _ heq => IpLayerPads.pads_nothing (IpMem R MB) s pr rq hd trivial heq)
    (fun s pr rq hd _ heq => TcpLayerTop.pads_nothing tmem s pr rq hd trivial heq)
    (UdpLayerTop.pads_nothing umem _)
    DatagramsEffect.up_protocol_total
    (stack_bounds_fit (UScalar.cast .U32 mtu) hmtu)
    (Machines.Calls.forward_refusal_default fictionet_core.layer.NoUnit
      (fictionet_interface_datagrams.IpSend U32 Unit) fictionet_interface_datagrams.SendRefusal)
    (Machines.Calls.forward_refusal_default fictionet_core.layer.NoUnit
      (fictionet_interface_datagrams.IpSend U32 Unit) fictionet_interface_datagrams.SendRefusal)
    start₁ start₂ openStart ⟨q₀, tagged₀, start₄⟩

/-- Parameterized open-API driven-run timeliness theorem (`net_on_time_open_of_link`). -/
theorem net_on_time_open_of_link {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (st : Stack R MB)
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
    (hinit : NetOpenStackInit medium address mtu loopback sources ipv4Ids st key cookieKey tmem tBuf tRuns tRows tOwed tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀)
    {T : Nat} {s} {D : List Nat}
    (run : Machines.Calls.DrivenReach
      (netStackT R MB tmem umem)
      (Machines.Calls.stackApi (StackHeadlineJoin.tcpHostApiOn tmem (UScalar.cast .U32 mtu)) (netUdpApi umem))
      (Machines.Calls.pairBackUp (fun _ _ => True) (fun _ _ => True))
      (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True))
      (netStackInside R MB tmem umem)
      (netStackOf st tcp₀ udp₀) T s D) :
    StackOnTime StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer netRouted
      (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
      (netIpRfc mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading
      (TcpLayerTopJoin.openResolutionForm tcfg (UScalar.cast .U32 mtu) key cookieKey)
      TcpProtoSpec.HostCalls.tcpReading
      (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpResolutionReading
      s T D := by
  obtain ⟨Rel, hstart, hm⟩ :=
    net_meets_rfc_open_of_link hlink medium address mtu loopback sources ipv4Ids st key cookieKey tmem tBuf tRuns tRows tOwed
      tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀ hinit
  obtain ⟨c, n, facts, hfacts, -, -, ⟨q₀, tagged₀, start₄⟩, m₄⟩ :=
    UdpLayerTop.udp_meets_rfc_with_relation umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  subst hfacts
  exact stackOnTime_of_below hm hstart
    (_root_.Link.Calls.rfc_recoverable_empty _)
    (netIpRfc_recoverable_empty _ _ _)
    (TcpProtoSpec.HostCalls.recoverable_with_resolution TcpProtoSpec.HostCalls.ResolutionTrace.empty
      TcpProtoSpec.HostCalls.tcp_recoverable_empty)
    (udp_resolution_recoverable_of_meetsRfc m₄ ⟨q₀, tagged₀, start₄⟩)
    run

end NetTopCore
