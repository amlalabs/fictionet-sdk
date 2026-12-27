-- OLD: this is not about the code that runs. It is about core's Chain/Pair join. Net::poll runs the join in crates/stack/src. The theorem about the running code is `StackGlue.Poll.public_net_trace_correspondence`; the RFC theorem over it, `net_runs_rfc`, is not proven yet.
import LinkLayer.Top.Constants
import DatagramsInterface.Effect.UpProtocol
import LayerJoin.Effect.LayerDefaults
import TcpLayer.Lemmas.Start.ResolutionWaiters
import NetProofs.Lemmas.TopCore.Lessons
import NetProofs.Lemmas.TopCore.Resolution
import TcpLayer.Top.CallForm.ClosedResolution
import UdpLayer.Top.Join.Resolution
import UdpLayer.Top.Join.Learned

/-! # `NetTopCore`: whole-stack safety and timeliness over `Stack.new` -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open scoped TcpLayerTop

set_option autoImplicit false

namespace NetTopCore

variable {R MB : Usize}


/-! ## 5. Initialization bundles & parameterized stack theorems -/

/-- Unconditional initialization hypotheses:
`netStackNew` constructs `st` and applies the device capability. `Udp.new` constructs `udp₀` over
lawful storage, and `tcp₀` is a clean closed-row TCP table over lawful storage
(matching `TcpLayerTop.tcp_meets_rfc`). Zero fixed MTU or buffer literals. -/
structure NetStackInit {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (mtu : Usize)
    (loopback : Bool)
    (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (st : Stack R MB)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (tn : Usize)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD) : Prop where
  stack_new : netStackNew R MB medium address mtu loopback sources ipv4Ids = ok (some st)
  mtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val
  tcp_owed_lawful : Machines.Storage.SliceLawful
    tmem.coreconvertAsRefSelf_OwedSliceOwedInst
    tmem.coreconvertAsMutSelf_OwedSliceOwedInst
  tcp_rows_lawful : Machines.Storage.RowsLawful
    tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
  tcp_owed_empty : tcp₀.owed_len = 0#usize
  tcp_owed_cap : ∀ places,
    tmem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref tcp₀.owed = ok places →
    tcp₀.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max
  tcp_reports_false : tcp₀.reports_owed = false
  tcp_deferred_zero : tcp₀.deferred_mask = 0#u8
  tcp_clock_below : tcp₀.clock.val < fictionet_layer_tcp.seq.FAR.val - 1
  tcp_count : tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count tcp₀.rows = ok tn
  tcp_closed : ∀ i row, i.val < tn.val →
    tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tcp₀.rows i = ok (some row) →
    row.state = .Closed ∧ row.owes = false ∧ row.timers.wake = fictionet_layer_tcp.seq.FAR
  tcp_started : ∃ config arenas key initial,
    fictionet_layer_tcp.Tcp.new tmem config arenas key = ok (some initial) ∧
    fictionet_layer_tcp.Tcp.set_device_mtu tmem initial (UScalar.cast .U32 mtu) = ok tcp₀
  udp_meta_lawful : Machines.Storage.SliceLawful
    umem.coreconvertAsRefSelf_MetaSliceMetaInst
    umem.coreconvertAsMutSelf_MetaSliceMetaInst
  udp_payload_lawful : Machines.Storage.SliceLawful
    umem.coreconvertAsRefSelf_PayloadSliceU8Inst
    umem.coreconvertAsMutSelf_PayloadSliceU8Inst
  udp_rows_lawful : Machines.Storage.RowsLawful
    umem.fictionet_corelayerRowsSelf_RowsSocketInst
  udp_new : fictionet_layer_udp.Udp.new umem ucfg uhost uarenas = ok (some udp₀)

/-- The rows are cleared by construction before the stack starts polling. -/
theorem NetStackInit.tcp_waiters_cleared {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize}
    {loopback : Bool} {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {st : Stack R MB}
    {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
    {tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {tn : Usize}
    {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD}
    {ucfg : fictionet_layer_udp.memory.Config} {uhost : fictionet_layer_udp.memory.HostConfig}
    {uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD}
    {udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (init : NetStackInit medium address mtu loopback sources ipv4Ids st tmem tcp₀ tn umem ucfg uhost uarenas udp₀) :
    TcpLayerTop.RowsUntagged tmem tcp₀.rows := by
  obtain ⟨config, arenas, key, initial, start, device⟩ := init.tcp_started
  exact (TcpLayerTop.RowsUntagged.of_new init.tcp_rows_lawful start).on_device device

/-- The net stack (`Chain Link (Chain Ip (Pair Tcp Udp))`) with its lesson
instances. -/
abbrev netStackT {M Bf Rn Rw Ow UX UM UP UR UAD : Type} (R MB : Usize)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :=
  Machines.Calls.stackT netRouted netLinkTakes (netIpTakes R MB) (netTcpTakes tmem) (netUdpTakes umem)
    (netTell₂ R MB) (netRead₂ tmem umem) netTell₁ (netRead₁ R MB tmem umem)

/-- Where the net stack defers inside. -/
abbrev netStackInside {M Bf Rn Rw Ow UX UM UP UR UAD : Type} (R MB : Usize)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :=
  Machines.Calls.stackInside netRouted netLinkTakes (netIpTakes R MB) (netTcpTakes tmem) (netUdpTakes umem)
    (netTell₂ R MB) (netRead₂ tmem umem)

/-- Parameterized whole-stack safety theorem (`net_meets_rfc_of_link`), IP's
lessons recorded as its `pathTooBig` calls and what IP took from below handed
up by the link (`StackTcpHandOff.linkV6Ok`). -/
theorem net_meets_rfc_of_link {M Bf Rn Rw Ow Secret UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {st : Stack R MB}
    {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow} (cfgOf : Secret → TcpProtoSpec.LocalConfig)
    (secret : Secret) (tolPpm : Nat) (tcfg : TcpProtoSpec.EndpointConfig)
    {tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {tn : Usize}
    {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD} {ucfg : fictionet_layer_udp.memory.Config}
    {uhost : fictionet_layer_udp.memory.HostConfig} {uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD}
    {udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hinit : NetStackInit medium address mtu loopback sources ipv4Ids st tmem tcp₀ tn umem ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧ Machines.Calls.StackMeetsRfcBelow netRouted netLinkTakes
        (netIpTakes R MB) (netTcpTakes tmem) (netUdpTakes umem)
        (netTell₂ R MB) (netRead₂ tmem umem) netTell₁ (netRead₁ R MB tmem umem)
        netLinkApi (netIpApi R MB) (Machines.Calls.Api.none _) (netUdpApi umem)
        (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
        (netIpRfc mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm tcfg)
        tcpReadingN
        (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpResolutionReading
        (_root_.Link.Calls.linkMaxFrameFor (UScalar.cast .U32 mtu)) RfcFormIpReading.ipMaxPacketLen
        TcpProtoSpec.maxIpPayload Udp.maxLength
        (fun _ _ => True) (fun _ _ => True) Udp.Host.udpBack
        (fun _ _ => False) (fun _ _ => True)
        StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer (StackTcpHandOff.linkV6Ok (UScalar.cast .U32 mtu))
        Rel
        (_root_.Link.Calls.linkSizedDownFor (UScalar.cast .U32 mtu)) _root_.Link.Calls.linkSized
        (fun rq n => n = rq.payload.val) (fun _ _ => True) (fun _ _ => True)
        none (some Udp.Host.udpArrivalEvidence) true := by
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
  obtain ⟨Rel₃, start₃, m₃_raw, keeps₃, failed₃⟩ :=
    TcpLayerTop.tcp_meets_rfc_quiet_resolving tmem cfgOf secret tolPpm tcfg tcp₀ tn
      (lawfulOwed_of_sliceLawful tmem hinit.tcp_owed_lawful)
      hinit.tcp_rows_lawful
      hinit.tcp_owed_empty hinit.tcp_owed_cap hinit.tcp_reports_false
      hinit.tcp_deferred_zero hinit.tcp_clock_below hinit.tcp_count hinit.tcp_closed
      hinit.tcp_waiters_cleared
  have m₃ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    m₃_raw max_payload_le_usize_max_tcp
    (fun rq octets o h => by
      cases o with
      | reply _ _ _ => exact h.2.2.2.1.symm
      | conn _ _ _ => cases h)
  have q₃ := StackTcpQuiet.tcp_learns_quiet_of (mem := tmem) (I := fun s h => ∃ l, Rel₃ s l h)
    (valid := fun _ => True) (fun ⟨l, r⟩ => ⟨l, keeps₃ _ l _ r⟩) (fun _ _ _ => trivial)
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
        (StackJoinParts.LearnsQuiet.within q₃ (fun r => keeps₃ _ _ _ r) _ _ T)
        (StackJoinParts.LearnsQuiet.within q₄ (fun ⟨q, tagged, related, stable⟩ =>
          ⟨q, tagged, { related with sim := by cases related.sim; constructor <;> assumption }, stable⟩) _ _ T))
      (StackIpLessons.ip_told_rec_within (valid := fun _ => True) m₂' (Machines.Calls.middles g) T))
    (fun _ _ => Machines.Calls.JoinLessons.of_stutter
      (StackHeadlineJoin.ipTransportsLearn_stutter (IpMem R MB) tmem umem))
    (fun _ _ => StackHeadlineJoin.transports_calls (IpMem R MB) tmem umem)
    (fun _ _ => StackHeadlineJoin.link_ipTransports_calls (IpMem R MB) tmem umem)
    (fun g T => net_ip_pair_resolution (by subst ipEq; exact fun related => related.take_failed_v6) _ T
      (fun t nonzero ⟨l, related, stamped⟩ =>
        let ⟨a', run, after⟩ := failed₃ T t nonzero related
        ⟨a', run, l, after, stamped⟩)
      (fun t _ related => UdpLayerTop.udp_resolution_failed_within udpRows sendFacts t related))
    (fun g T => net_link_resolution shape₁ _ T)
    m₁ m₂' m₃ m₄
    (StackTcpHandOff.link_hands_v6_ok (Rel := Rel₁) _ _ _ _ _ _ _ _ _ (UScalar.cast .U32 mtu)
      (fun _ _ _ r => m₁.kept r))
    (fun s h x i mem => StackHeadlineJoin.ip_hands_udp_evidence (Rel := Rel₂)
      (fun _ _ _ r => IpLayerTop.kept_anyIds4 (m₂'.kept r)) s h x i.1 mem)
    (fun s pr rq hd _ heq => IpLayerPads.pads_nothing (IpMem R MB) s pr rq hd trivial heq)
    (fun s pr rq hd _ heq => TcpLayerTop.pads_nothing tmem s pr rq hd trivial heq)
    (UdpLayerTop.pads_nothing umem _)
    DatagramsEffect.up_protocol_total
    (stack_bounds_fit (UScalar.cast .U32 mtu) hmtu)
    (Machines.Calls.forward_refusal_default fictionet_core.layer.NoUnit
      (fictionet_interface_datagrams.IpSend U32 Unit) fictionet_interface_datagrams.SendRefusal)
    (Machines.Calls.forward_refusal_default fictionet_core.layer.NoUnit
      (fictionet_interface_datagrams.IpSend U32 Unit) fictionet_interface_datagrams.SendRefusal)
    start₁ start₂ start₃ ⟨q₀, tagged₀, start₄⟩

/-- Parameterized driven-run timeliness theorem (`net_on_time_of_link`). -/
theorem net_on_time_of_link {M Bf Rn Rw Ow Secret UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {st : Stack R MB}
    {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow} (cfgOf : Secret → TcpProtoSpec.LocalConfig)
    (secret : Secret) (tolPpm : Nat) (tcfg : TcpProtoSpec.EndpointConfig)
    {tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {tn : Usize}
    {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD} {ucfg : fictionet_layer_udp.memory.Config}
    {uhost : fictionet_layer_udp.memory.HostConfig} {uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD}
    {udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hinit : NetStackInit medium address mtu loopback sources ipv4Ids st tmem tcp₀ tn umem ucfg uhost uarenas udp₀)
    {T : Nat} {s} {D : List Nat}
    (run : Machines.Calls.DrivenReach (netStackT R MB tmem umem)
      (Machines.Calls.stackApi (Machines.Calls.Api.none _) (netUdpApi umem))
      (Machines.Calls.pairBackUp (fun _ _ => False) (fun _ _ => True))
      (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True))
      (netStackInside R MB tmem umem)
      (netStackOf st tcp₀ udp₀) T s D) :
    StackOnTime StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer netRouted
      (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
      (netIpRfc mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading
      (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm tcfg)
      tcpReadingN
      (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpResolutionReading
      s T D := by
  obtain ⟨Rel, hstart, hm⟩ :=
    net_meets_rfc_of_link hlink cfgOf secret tolPpm tcfg hinit
  obtain ⟨c, n, facts, hfacts, -, -, ⟨q₀, tagged₀, start₄⟩, m₄⟩ :=
    UdpLayerTop.udp_meets_rfc_with_relation umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  subst hfacts
  exact stackOnTime_of_below hm hstart
    (_root_.Link.Calls.rfc_recoverable_empty _)
    (netIpRfc_recoverable_empty _ _ _)
    TcpProtoSpec.HostCalls.tcp_recoverable_empty
    (udp_resolution_recoverable_of_meetsRfc m₄ ⟨q₀, tagged₀, start₄⟩)
    run

end NetTopCore
