import StackProofs.Acceptance.OnMemory
import StackProofs.Lemmas.HeadlineJoinCore
import StackProofs.Lemmas.HeadlineResolution
import LinkLayer.Top.LimitKept
import LinkLayer.Top.Nd.Bridge
import LinkLayer.Effect.New
import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Top.CallForm.ClosedResolution
import TcpLayer.Lemmas.Start.ResolutionWaiters
import TcpLayer.Top.Join.ResolutionCallbacks
import TcpLayer.Top.Calls.NewRowRuns
import TcpLayer.Top.Join.ResolutionMeets
import IpLayer.Top.Join.MeetsRfcJoin

/-! # Headline whole-stack joins over the four real layer theorems

The four layers' own theorems (`LinkLayerNdBridge.link_meets_rfc`,
`IpLayerTop.ip_meets_rfc_join`, for TCP a step of its release theorem
(`TcpLayerTopJoin.tcp_meets_open_resolution`) or, where TCP has no API,
`TcpLayerTop.tcp_meets_rfc_quiet_of_rows`, and
`UdpLayerTop.udp_meets_rfc_with_relation`) joined in both shapes of the
stack (`Machines.Calls.stack_reach_joined_below`,
`Machines.Calls.iface_reach_joined_recorded`), with the joins' lessons
(`StackIpLessons.ip_lessons`, `StackIpLessons.link_ip_lessons_below`,
`link_ip_lessons`, the transports' `LearnsQuiet.pair`) and retries
(`HeadlineJoinCore`). -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls
open StackIpTold StackIpLessons

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackHeadlineJoin

open scoped TcpLayerTop

/-- **The join with no TCP connection (interface shape).** The four layers
just built, joined as the interface builds them (`Chain (Chain Link Ip)
(Pair Tcp Udp)`), with TCP (`TcpLayerTop.tcp_meets_rfc_quiet_of_rows`): every state
a run of the stack's calls reaches has each layer's log allowed by its own
RFC spec on what crossed it, Link joined to IP, and IP joined to the pair on
its history with its lesson events (the `pathTooBig` calls it was told as,
`ipLessonCall`, and their answers) taken out. TCP's RFC configuration is any, not the
host's own.

It does not cover a TCP connection: TCP has no API here (`Api.none`), and no cookie key.
`iface_reach_joined_open_api` has TCP's calls; its form of TCP is another one, and that it
gives this one is not proved. Nor does it say that a call returns, or that no deadline is
missed. -/
theorem iface_reach_joined_real
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : lm.Arenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      ipMem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      ipMem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow Secret : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (tcpCfg : TcpProtoSpec.EndpointConfig) (nTcp : Usize)
    (hOwed : lawfulOwedN tcpMem)
    (hTcpRows : rowsOkN tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s}
    (startLink : fictionet_layer_link.Link.new lm.mem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some s₀.lower.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.lower.upper))
    (hTcpLen : s₀.upper.first.owed_len = 0#usize)
    (hTcpCap : ∀ places,
      tcpMem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.upper.first.owed = ok places →
      s₀.upper.first.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max)
    (hTcpRep : s₀.upper.first.reports_owed = false)
    (hTcpDef : s₀.upper.first.deferred_mask = 0#u8)
    (hTcpClock : s₀.upper.first.clock.val < fictionet_layer_tcp.seq.FAR.val - 1)
    (hTcpN : tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₀.upper.first.rows = ok nTcp)
    (hTcpClosed : ∀ i row, i.val < nTcp.val →
      tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.upper.first.rows i = ok (some row) →
      row.state = .Closed ∧ row.owes = false ∧ row.timers.wake = fictionet_layer_tcp.seq.FAR ∧
        row.reset = .None)
    (tcpLayout : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas MT Bf Rn Rw Ow)
    (tcpKey : Std.Array U8 32#usize)
    (tcpStart : fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow)
    (startTcp : fictionet_layer_tcp.Tcp.new tcpMem tcpLayout tcpArenas tcpKey = ok (some tcpStart))
    (tcpDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcpMem tcpStart deviceMtu =
      ok s₀.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.second))
    (run : Reach (ifaceShapeT lm ipMem tcpMem udpMem)
      (chainApi (pairApi (Api.none (fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow)) (udpApi udpMem)))
      (pairBackUp (fun _ _ => False) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms
        linkCfg.upward_notices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        linkArenas.owed_up.val.length deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
      (FictionetSpec.Ip.Ipv4IdentificationCounted (IpLayerTop.ipIdCounter ipCfg))
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val ipLimits.slots.val)
      IpLayerHost.ipChoices
    let r₃ := TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage
      cfgOf secret tolPpm tcpCfg
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udpMem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ tcpReadingN
        r₄ Udp.Host.udpResolutionReading ipUpRouted s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  intro r₁ r₂ r₃ v4 v6 s4 r₄
  have hmtu := (LinkEffect.link_new_device_mtu lm.mem linkCfg linkArenas medium linkAddr
    linkSources deviceMtu _ startLink).2
  obtain ⟨Rel₁, start₁, m₁, linkShape⟩ := LinkLayerTop.link_rel_of_deps lm linkCfg linkArenas medium linkAddr
    linkSources deviceMtu s₀.lower.lower startLink LinkLayerNdBridge.topDeps
  have hand₁ := StackTcpHandOff.link_hands_v6_ok (Rel := Rel₁) _ _ _ _ _ _ _ _ _ _ deviceMtu (fun _ _ _ r => m₁.kept r)
  obtain ⟨groups4', groups6', Rel₂, rel₂Eq, start₂, m₂, ipCalls⟩ := IpLayerTop.ip_meets_rfc_join ipMem hA4 hA6 hR4 hR6 hSl hRe hMs
    hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6 s₀.lower.upper startIp
  rw [ipBackUp_eq_pairBack] at m₂
  have networkResolution : JoinResolution lm.takes (ipTakes ipMem) (fun s h => ∃ l, Rel₁ s l h)
      (fun s h => ∃ l, Rel₂ s l h) (fun _ => True) := by
    rw [rel₂Eq]
    exact link_ip_resolution ipMem linkShape _ ipCfg addrs4.val groups4' groups6' _ _
  obtain ⟨Rel₃, start₃, m₃raw, keeps₃, lw, quietRel⟩ :=
    TcpLayerTop.tcp_meets_rfc_quiet_of_rows tcpMem cfgOf secret tolPpm
      tcpCfg s₀.upper.first nTcp hOwed hTcpRows hTcpLen hTcpCap hTcpRep hTcpDef hTcpClock hTcpN hTcpClosed
      (TcpLayerTop.RowsUntagged tcpMem)
      ((TcpLayerTop.RowsUntagged.of_new hTcpRows startTcp).on_device tcpDevice)
      TcpLayerTop.RowsUntagged.of_reads
  have m₃ := meetsRfc_strengthen_sizedDown_noUnit m₃raw tcpReadingN_down_len
  have q₃ : LearnsQuiet (tcpTakes tcpMem) (TcpLayerTopJoin.tcpLearns tcpMem) (fun s h => ∃ l, Rel₃ s l h)
      (fun _ => True) (fun s => s.too_big) (fun s => { s with too_big := none }) :=
    StackTcpQuiet.tcp_learns_quiet_of (fun ⟨l, r⟩ => ⟨l, keeps₃ _ l _ r⟩) (fun _ _ _ => trivial)
  have hand₂ : HandsOff (fun s h => (∃ l, Rel₂ s l h) ∧ FromBelow (StackTcpHandOff.linkV6Ok deviceMtu) h)
      (fun x => evidenceOk (none : Option (StackUdpHandOff.IpUp → Prop)) x ∧
        evidenceOk (some Udp.Host.udpArrivalEvidence) x) :=
    fun s h x i mem => ip_hands_udp_evidence (Rel := Rel₂) (fun _ _ _ r => IpLayerTop.kept_anyIds4 (m₂.kept r)) s h x i.1 mem
  obtain ⟨c, n, facts, hfacts, -, -, ⟨q₀, tagged₀, start₄⟩, m₄raw⟩ := UdpLayerTop.udp_meets_rfc_with_relation
    udpMem hUM hUP hURows udpCfg udpHost udpArenas s₀.upper.second startUdp
  subst hfacts
  have m₄ := meetsRfc_strengthen_sizedDown_noUnit m₄raw udpReading_down_len
  let udpFacts := Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6 udpHost.size4_max udpHost.size6_max
    udpCfg.payload_bytes udpHost.ephemeral_key
    (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
    fictionet_layer_udp.ephemeral_draw
  have q₄ := UdpLayerTop.udp_resolution_learns_quiet (mem := udpMem) (c := c) (n := n)
    (facts := udpFacts) (valid := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
  have udpRows : UdpLayerSim.RowsOk udpMem.fictionet_corelayerRowsSelf_RowsSocketInst := by
    obtain ⟨agree, write, past, noneBack⟩ := hURows
    exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩
  have transportResolution : JoinResolution (linkIpTakes lm ipMem) (transportsT tcpMem udpMem)
      (ChainInv lm.takes (ipTakes ipMem) (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h)
        (fun s h => ∃ l q tagged, UdpLayerTop.StableCallRel udpMem c udpFacts n s l h q tagged))
      (fun _ => True) := by
    apply JoinResolution.pairUpperResolving
    · intro _ _ related
      rw [rel₂Eq] at related ⊢
      exact link_ip_take_failed ipMem (fun s h => ∃ l, Rel₁ s l h) _ ipCfg addrs4.val
        groups4' groups6' _ linkTold (ipLearns ipMem) related
    · intro _ _ request related
      have ipLaw := m₂.lawful
      rw [rel₂Eq] at related ipLaw networkResolution ⊢
      exact link_ip_outer_resolving ipMem (fun s h => ∃ l, Rel₁ s l h) _ ipCfg addrs4.val
        groups4' groups6' _ linkTold (ipLearns ipMem) ipLaw networkResolution request related
    · rintro _ _ _ _ _ now token _ took _ ⟨log, related⟩
      have nonzero := (link_ip_failed_token ipMem linkTold (ipLearns ipMem) took).2
      rw [quietRel] at related ⊢
      obtain ⟨next, run, kept⟩ := TcpLayerTop.closed_failed hTcpRows (fun _ => rfl) now token nonzero related
      exact ⟨next, run, log, kept⟩
    · intro _ _ _ _ _ now token _ _ _ related
      exact UdpLayerTop.udp_resolution_failed (.of_chain hUM) (.of_chain hUP) udpRows now token related
    · intro _ _ _ _ _ _ _ _ _ _ token _ _ _ before prepare ready defer
      rw [quietRel] at before ready ⊢
      exact TcpLayerTop.closed_waiting_from_ready cfgOf secret tolPpm tcpCfg hTcpRows hTcpClock
        token before prepare ready defer
    · intro _ _ _ _ _ _ _ _ _ _ token _ receipt _ before prepare ready _
      exact udp_waiting_on_link_ip ipMem linkTold (ipLearns ipMem) hUM hUP hURows token receipt before prepare ready
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, -, -, -, -, j, jp⟩ :=
    iface_reach_joined_recorded m₁ m₂ m₃ m₄ (chainInv_handsOff hand₁ hand₂)
      (fun t pr rq hd _ h => IpLayerPads.pads_nothing ipMem t pr rq hd trivial h)
      (fun t pr rq hd _ h => TcpLayerTop.pads_nothing tcpMem t pr rq hd trivial h)
      (UdpLayerTop.pads_nothing udpMem _)
      (fun _ _ b _ => LinkLayerTop.arrive_ne_held b) ipUpRouted_total
      (iface_bounds_le_usize_max deviceMtu hmtu) (fun _ _ => rfl) (fun _ _ => rfl)
      (link_ip_lessons ipMem)
      (link_ip_lessons_below ipMem (okT := fun _ => True) (valid := fun _ => True)
        (I₁ := fun s h => ∃ l, Rel₁ s l h) (I := fun s h => ∃ l, Rel₂ s l h)
        (LearnsQuiet.pair q₃ q₄) (ip_told_rec (okT := fun _ => True) (valid := fun _ => True) m₂))
      (ipCalls link_want_retry) (linkIp_transports_calls ipMem tcpMem udpMem)
      networkResolution transportResolution run.withScheduleCalls start₁ start₂ start₃ ⟨q₀, tagged₀, start₄⟩
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j, jp⟩

/-- **The join with no TCP connection (the stack's own shape).** As
`iface_reach_joined_real`, over `Chain Link (Chain Ip (Pair Tcp Udp))`, and it leaves out the
same. `stack_reach_joined_open_api` has TCP's calls. -/
theorem stack_reach_joined_real
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : lm.Arenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      ipMem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      ipMem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow Secret : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (tcpCfg : TcpProtoSpec.EndpointConfig) (nTcp : Usize)
    (hOwed : lawfulOwedN tcpMem)
    (hTcpRows : rowsOkN tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s}
    (startLink : fictionet_layer_link.Link.new lm.mem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some s₀.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.upper.lower))
    (hTcpLen : s₀.upper.upper.first.owed_len = 0#usize)
    (hTcpCap : ∀ places,
      tcpMem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.upper.upper.first.owed = ok places →
      s₀.upper.upper.first.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max)
    (hTcpRep : s₀.upper.upper.first.reports_owed = false)
    (hTcpDef : s₀.upper.upper.first.deferred_mask = 0#u8)
    (hTcpClock : s₀.upper.upper.first.clock.val < fictionet_layer_tcp.seq.FAR.val - 1)
    (hTcpN : tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₀.upper.upper.first.rows = ok nTcp)
    (hTcpClosed : ∀ i row, i.val < nTcp.val →
      tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.upper.upper.first.rows i = ok (some row) →
      row.state = .Closed ∧ row.owes = false ∧ row.timers.wake = fictionet_layer_tcp.seq.FAR ∧
        row.reset = .None)
    (tcpLayout : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas MT Bf Rn Rw Ow)
    (tcpKey : Std.Array U8 32#usize)
    (tcpStart : fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow)
    (startTcp : fictionet_layer_tcp.Tcp.new tcpMem tcpLayout tcpArenas tcpKey = ok (some tcpStart))
    (tcpDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcpMem tcpStart deviceMtu =
      ok s₀.upper.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.upper.second))
    (run : Reach (stackShapeT lm ipMem tcpMem udpMem)
      (chainApi (chainApi (pairApi (Api.none (fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow)) (udpApi udpMem))))
      (pairBackUp (fun _ _ => False) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms
        linkCfg.upward_notices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        linkArenas.owed_up.val.length deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
      (FictionetSpec.Ip.Ipv4IdentificationCounted (IpLayerTop.ipIdCounter ipCfg))
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val ipLimits.slots.val)
      IpLayerHost.ipChoices
    let r₃ := TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage
      cfgOf secret tolPpm tcpCfg
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udpMem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ tcpReadingN
        r₄ Udp.Host.udpResolutionReading ipUpRouted s.upper.upper.first_number s.upper.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  intro r₁ r₂ r₃ v4 v6 s4 r₄
  have hmtu := (LinkEffect.link_new_device_mtu lm.mem linkCfg linkArenas medium linkAddr
    linkSources deviceMtu _ startLink).2
  obtain ⟨Rel₁, start₁, m₁, linkShape⟩ := LinkLayerTop.link_rel_of_deps lm linkCfg linkArenas medium linkAddr
    linkSources deviceMtu s₀.lower startLink LinkLayerNdBridge.topDeps
  have hand₁ := StackTcpHandOff.link_hands_v6_ok (Rel := Rel₁) _ _ _ _ _ _ _ _ _ _ deviceMtu (fun _ _ _ r => m₁.kept r)
  obtain ⟨groups4', groups6', Rel₂, rel₂Eq, start₂, m₂, ipCalls⟩ := IpLayerTop.ip_meets_rfc_join ipMem hA4 hA6 hR4 hR6 hSl hRe hMs
    hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6 s₀.upper.lower startIp
  rw [ipBackUp_eq_pairBack] at m₂
  have networkResolution : JoinResolution lm.takes (ipTakes ipMem) (fun s h => ∃ l, Rel₁ s l h)
      (fun s h => ∃ l, Rel₂ s l h) (fun _ => True) := by
    rw [rel₂Eq]
    exact link_ip_resolution ipMem linkShape _ ipCfg addrs4.val groups4' groups6' _ _
  obtain ⟨Rel₃, start₃, m₃raw, keeps₃, lw, quietRel⟩ :=
    TcpLayerTop.tcp_meets_rfc_quiet_of_rows tcpMem cfgOf secret tolPpm
      tcpCfg s₀.upper.upper.first nTcp hOwed hTcpRows hTcpLen hTcpCap hTcpRep hTcpDef hTcpClock hTcpN hTcpClosed
      (TcpLayerTop.RowsUntagged tcpMem)
      ((TcpLayerTop.RowsUntagged.of_new hTcpRows startTcp).on_device tcpDevice)
      TcpLayerTop.RowsUntagged.of_reads
  have m₃ := meetsRfc_strengthen_sizedDown_noUnit m₃raw tcpReadingN_down_len
  have q₃ : LearnsQuiet (tcpTakes tcpMem) (TcpLayerTopJoin.tcpLearns tcpMem) (fun s h => ∃ l, Rel₃ s l h)
      (fun _ => True) (fun s => s.too_big) (fun s => { s with too_big := none }) :=
    StackTcpQuiet.tcp_learns_quiet_of (fun ⟨l, r⟩ => ⟨l, keeps₃ _ l _ r⟩) (fun _ _ _ => trivial)
  have hand₂ : HandsOff (fun s h => (∃ l, Rel₂ s l h) ∧ FromBelow (StackTcpHandOff.linkV6Ok deviceMtu) h)
      (fun x => evidenceOk (none : Option (StackUdpHandOff.IpUp → Prop)) x ∧
        evidenceOk (some Udp.Host.udpArrivalEvidence) x) :=
    fun s h x i mem => ip_hands_udp_evidence (Rel := Rel₂) (fun _ _ _ r => IpLayerTop.kept_anyIds4 (m₂.kept r)) s h x i.1 mem
  obtain ⟨c, n, facts, hfacts, -, -, ⟨q₀, tagged₀, start₄⟩, m₄raw⟩ := UdpLayerTop.udp_meets_rfc_with_relation
    udpMem hUM hUP hURows udpCfg udpHost udpArenas s₀.upper.upper.second startUdp
  subst hfacts
  have m₄ := meetsRfc_strengthen_sizedDown_noUnit m₄raw udpReading_down_len
  let udpFacts := Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6 udpHost.size4_max udpHost.size6_max
    udpCfg.payload_bytes udpHost.ephemeral_key
    (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
    fictionet_layer_udp.ephemeral_draw
  have q₄ := UdpLayerTop.udp_resolution_learns_quiet (mem := udpMem) (c := c) (n := n)
    (facts := udpFacts) (valid := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
  obtain ⟨agree, write, past, noneBack⟩ := hURows
  have udpRows : UdpLayerSim.RowsOk udpMem.fictionet_corelayerRowsSelf_RowsSocketInst :=
    ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩
  have transportResolution : JoinResolution (ipTakes ipMem) (transportsT tcpMem udpMem)
      (fun s h => ∃ l, Rel₂ s l h)
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h)
        (fun s h => ∃ l q tagged, UdpLayerTop.StableCallRel udpMem c udpFacts n s l h q tagged))
      (fun _ => True) := by
    apply JoinResolution.pairUpper
    · rintro _ _ ⟨log, related⟩
      rw [rel₂Eq] at related
      obtain ⟨token, next, took, advanced⟩ := related.take_failed_v6
      exact ⟨token, next, took, log, rel₂Eq.symm ▸ advanced⟩
    · intro _ _
      rfl
    · rintro ip next _ _ _ now token _ taken _ ⟨log, related⟩
      have read := IpEffect.ip_take_failed_v6_effect ipMem ip
      change (ipTakes ipMem).LayerInst.take_failed_v6 ip = _ at read
      rw [read] at taken
      have answer := (Prod.mk.inj (Library.ok_inj taken)).1
      have nonzero : token ≠ 0#u128 := by
        split at answer
        · cases answer
        · rename_i live
          obtain rfl := Option.some.inj answer
          exact live
      rw [quietRel] at related ⊢
      obtain ⟨out, run, keeps⟩ := TcpLayerTop.closed_failed hTcpRows (fun _ => rfl) now token nonzero related
      exact ⟨out, run, log, keeps⟩
    · intro _ _ _ _ _ now token _ _ _ related
      exact UdpLayerTop.udp_resolution_failed (.of_chain hUM) (.of_chain hUP) udpRows now token related
  have outerResolution := JoinResolution.chainUpper
    (tells := ipTold ipMem) (learns := transportsLearn tcpMem udpMem)
    (lo₀ := lm.takes) (lo := ipTakes ipMem) (up := transportsT tcpMem udpMem)
    (I₀ := fun s h => ∃ l, Rel₁ s l h)
    (I₁ := fun s h => Unlessoned ipLessonCall ipLessonAnswer (fun s h => ∃ l, Rel₂ s l h) s h ∧
      FromBelow (StackTcpHandOff.linkV6Ok deviceMtu) h)
    (I₂ := PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h)
      (fun s h => ∃ l q tagged, UdpLayerTop.StableCallRel udpMem c udpFacts n s l h q tagged))
    (okT := fun _ => True)
    (fun related => networkResolution.takeFailed related)
    (fun request related => networkResolution.resolving request related)
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, -, -, -, -, j, jp⟩ :=
    stack_reach_joined_below m₁ m₂ m₃ m₄ hand₁ hand₂
      (fun t pr rq hd _ h => IpLayerPads.pads_nothing ipMem t pr rq hd trivial h)
      (fun t pr rq hd _ h => TcpLayerTop.pads_nothing tcpMem t pr rq hd trivial h)
      (UdpLayerTop.pads_nothing udpMem _) ipUpRouted_total
      (stack_bounds_le_usize_max deviceMtu hmtu) (fun _ _ => rfl) (fun _ _ => rfl)
      (ip_lessons ipMem (okT := fun _ => True) (valid := fun _ => True)
        (I := fun s h => ∃ l, Rel₂ s l h) (LearnsQuiet.pair q₃ q₄) (ip_told_rec (okT := fun _ => True) (valid := fun _ => True) m₂))
      (JoinLessons.of_stutter (ipTransportsLearn_stutter ipMem tcpMem udpMem))
      (transports_calls ipMem tcpMem udpMem) (link_ipTransports_calls ipMem tcpMem udpMem)
      transportResolution outerResolution run start₁ start₂ start₃ ⟨q₀, tagged₀, start₄⟩
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j, jp⟩

/-- **Headline theorem (interface shape, open TCP API).** As
`iface_reach_joined_real`, with TCP's open API on the link's device: TCP
built (`Tcp.new`), its cookie key installed, and its device MTU set to the
link's (`Tcp.set_device_mtu`), meeting `openResolutionForm` on that device
(`TcpLayerTopJoin.tcp_meets_open_resolution`); TCP's arrival
evidence (an IPv6 datagram only on a device of MTU 0 or at least 1280) is
discharged by what came from below IP (`chainInv_handsOff`,
`StackTcpHandOff.ip_hands_transport_evidence`). -/
theorem iface_reach_joined_open_api
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : lm.Arenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      ipMem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      ipMem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (hTBuf : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst
      tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_RunsSliceRunInst
      tcpMem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : Machines.Storage.RowsLawful tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hTOwed : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_OwedSliceOwedInst
      tcpMem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas MT Bf Rn Rw Ow)
    (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s}
    (startLink : fictionet_layer_link.Link.new lm.mem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some s₀.lower.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.lower.upper))
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow}
    (startTcp : fictionet_layer_tcp.Tcp.new tcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcpMem tcp₁ deviceMtu = ok s₀.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.second))
    (run : Reach (ifaceShapeT lm ipMem tcpMem udpMem)
      (chainApi (pairApi (tcpHostApiOn tcpMem deviceMtu) (udpApi udpMem)))
      (pairBackUp (fun _ _ => True) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms
        linkCfg.upward_notices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        linkArenas.owed_up.val.length deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
      (FictionetSpec.Ip.Ipv4IdentificationCounted (IpLayerTop.ipIdCounter ipCfg))
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val ipLimits.slots.val)
      IpLayerHost.ipChoices
    let r₃ := TcpLayerTopJoin.openResolutionForm (TcpProtoSpec.HostCalls.tcpHostConfig tcpMem tcpCfg tcpArenas.rows) deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udpMem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpProtoSpec.HostCalls.tcpReading
        r₄ Udp.Host.udpResolutionReading ipUpRouted s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  intro r₁ r₂ r₃ v4 v6 s4 r₄
  have hmtu := (LinkEffect.link_new_device_mtu lm.mem linkCfg linkArenas medium linkAddr
    linkSources deviceMtu _ startLink).2
  obtain ⟨Rel₁, start₁, m₁, linkShape⟩ := LinkLayerTop.link_rel_of_deps lm linkCfg linkArenas medium linkAddr
    linkSources deviceMtu s₀.lower.lower startLink LinkLayerNdBridge.topDeps
  have hand₁ := StackTcpHandOff.link_hands_v6_ok (Rel := Rel₁) _ _ _ _ _ _ _ _ _ _ deviceMtu (fun _ _ _ r => m₁.kept r)
  obtain ⟨groups4', groups6', Rel₂, rel₂Eq, start₂, m₂, ipCalls⟩ := IpLayerTop.ip_meets_rfc_join ipMem hA4 hA6 hR4 hR6 hSl hRe hMs
    hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6 s₀.lower.upper startIp
  rw [ipBackUp_eq_pairBack] at m₂
  have networkResolution : JoinResolution lm.takes (ipTakes ipMem) (fun s h => ∃ l, Rel₁ s l h)
      (fun s h => ∃ l, Rel₂ s l h) (fun _ => True) := by
    rw [rel₂Eq]
    exact link_ip_resolution ipMem linkShape _ ipCfg addrs4.val groups4' groups6' _ _
  have hmin := LinkEffect.link_new_device_mtu_min lm.mem linkCfg linkArenas medium linkAddr
    linkSources deviceMtu _ startLink
  have start₃ := TcpLayerTopStart.tcp_new_inv_plus_keyed tcpMem hTBuf hTRuns hTRows hTOwed tcpCfg
    tcpArenas tcpKey tcp₀ tcp₁ startTcp cookieKey deviceMtu installed _ onDevice (Or.inr ⟨hmin, hmtu⟩)
  let laws : TcpLayerTopInv.TcpStorageLaws tcpMem := ⟨hTBuf, hTRuns, hTRows, hTOwed⟩
  let Rel₃ := TcpLayerTopJoin.OpenResolutionRel tcpMem laws (TcpProtoSpec.HostCalls.tcpHostConfig tcpMem tcpCfg tcpArenas.rows) tcpKey cookieKey deviceMtu
  have cleared := ((TcpLayerTopJoin.RowsUntagged.on_cookie_key
    (TcpLayerTop.RowsUntagged.of_new hTRows startTcp) installed).on_device onDevice)
  have openStart : Rel₃ _ [] [] :=
    .start start₃ cleared (TcpTop.new_rowRuns laws startTcp installed onDevice)
  have m₃ := meetsRfc_strengthen_sizedDown_noUnit
    (TcpLayerTopJoin.tcp_meets_open_resolution (settled := fun _ _ => False) (laws := laws) (config := (TcpProtoSpec.HostCalls.tcpHostConfig tcpMem tcpCfg tcpArenas.rows))
      (key := tcpKey) (cookieKey := cookieKey) (deviceMtu := deviceMtu)) tcpReading_down_len
  have q₃ := StackTcpQuiet.tcp_learns_quiet_of (mem := tcpMem)
    (I := fun state history => ∃ log, Rel₃ state log history) (valid := fun _ => True)
    (fun ⟨log, r⟩ => ⟨log, r.with_too_big none⟩) (fun _ _ _ => trivial)
  have hand₂ := StackTcpHandOff.ip_hands_transport_evidence (Rel := Rel₂) (fun _ _ _ r => IpLayerTop.kept_anyIds4 (m₂.kept r)) deviceMtu
  obtain ⟨c, n, facts, hfacts, -, -, ⟨q₀, tagged₀, start₄⟩, m₄raw⟩ := UdpLayerTop.udp_meets_rfc_with_relation
    udpMem hUM hUP hURows udpCfg udpHost udpArenas s₀.upper.second startUdp
  subst hfacts
  have m₄ := meetsRfc_strengthen_sizedDown_noUnit m₄raw udpReading_down_len
  let udpFacts := Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6 udpHost.size4_max udpHost.size6_max
    udpCfg.payload_bytes udpHost.ephemeral_key
    (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
    fictionet_layer_udp.ephemeral_draw
  have q₄ := UdpLayerTop.udp_resolution_learns_quiet (mem := udpMem) (c := c) (n := n)
    (facts := udpFacts) (valid := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
  have udpRows : UdpLayerSim.RowsOk udpMem.fictionet_corelayerRowsSelf_RowsSocketInst := by
    obtain ⟨agree, write, past, noneBack⟩ := hURows
    exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩
  have transportResolution : JoinResolution (linkIpTakes lm ipMem) (transportsT tcpMem udpMem)
      (ChainInv lm.takes (ipTakes ipMem) (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h)
        (fun s h => ∃ l q tagged, UdpLayerTop.StableCallRel udpMem c udpFacts n s l h q tagged))
      (fun _ => True) := by
    apply JoinResolution.pairUpperResolving
    · intro _ _ related
      rw [rel₂Eq] at related ⊢
      exact link_ip_take_failed ipMem (fun s h => ∃ l, Rel₁ s l h) _ ipCfg addrs4.val
        groups4' groups6' _ linkTold (ipLearns ipMem) related
    · intro _ _ request related
      have ipLaw := m₂.lawful
      rw [rel₂Eq] at related ipLaw networkResolution ⊢
      exact link_ip_outer_resolving ipMem (fun s h => ∃ l, Rel₁ s l h) _ ipCfg addrs4.val
        groups4' groups6' _ linkTold (ipLearns ipMem) ipLaw networkResolution request related
    · rintro _ _ _ _ _ now token _ took _ related
      have nonzero := (link_ip_failed_token ipMem linkTold (ipLearns ipMem) took).2
      exact TcpLayerTopJoin.tcp_resolution_failed now token nonzero related
    · intro _ _ _ _ _ now token _ _ _ related
      exact UdpLayerTop.udp_resolution_failed (.of_chain hUM) (.of_chain hUP) udpRows now token related
    · intro _ _ _ _ _ _ _ _ _ hd token _ receipt _ before prepare ready _
      have nonzero := (link_ip_resolution_token ipMem linkTold (ipLearns ipMem) hd.requested receipt).1
      exact TcpLayerTopJoin.tcp_resolution_waiting TcpLayerTopJoin.tcp_prepare_keeps
        token nonzero before prepare ready
    · intro _ _ _ _ _ _ _ _ _ _ token _ receipt _ before prepare ready _
      exact udp_waiting_on_link_ip ipMem linkTold (ipLearns ipMem) hUM hUP hURows token receipt before prepare ready
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, -, -, -, -, j, jp⟩ :=
    iface_reach_joined_recorded m₁ m₂ m₃ m₄ (chainInv_handsOff hand₁ hand₂)
      (fun t pr rq hd _ h => IpLayerPads.pads_nothing ipMem t pr rq hd trivial h)
      (fun t pr rq hd _ h => TcpLayerTop.pads_nothing tcpMem t pr rq hd trivial h)
      (UdpLayerTop.pads_nothing udpMem _)
      (fun _ _ b _ => LinkLayerTop.arrive_ne_held b) ipUpRouted_total
      (iface_bounds_le_usize_max deviceMtu hmtu) (fun _ _ => rfl) (fun _ _ => rfl)
      (link_ip_lessons ipMem)
      (link_ip_lessons_below ipMem (okT := fun _ => True) (valid := fun _ => True)
        (I₁ := fun s h => ∃ l, Rel₁ s l h) (I := fun s h => ∃ l, Rel₂ s l h)
        (LearnsQuiet.pair q₃ q₄) (ip_told_rec (okT := fun _ => True) (valid := fun _ => True) m₂))
      (ipCalls link_want_retry) (linkIp_transports_calls ipMem tcpMem udpMem)
      networkResolution transportResolution run.withScheduleCalls start₁ start₂ openStart ⟨q₀, tagged₀, start₄⟩
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j, jp⟩

/-- **Headline theorem (the stack's own shape, open TCP API).** As
`iface_reach_joined_open_api`, over `Chain Link (Chain Ip (Pair Tcp Udp))`,
TCP's arrival evidence discharged by what came from below IP
(`stack_reach_joined_below`). -/
theorem stack_reach_joined_open_api
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : lm.Arenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      ipMem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      ipMem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (hTBuf : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst
      tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_RunsSliceRunInst
      tcpMem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : Machines.Storage.RowsLawful tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hTOwed : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_OwedSliceOwedInst
      tcpMem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas MT Bf Rn Rw Ow)
    (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s}
    (startLink : fictionet_layer_link.Link.new lm.mem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some s₀.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.upper.lower))
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow}
    (startTcp : fictionet_layer_tcp.Tcp.new tcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcpMem tcp₁ deviceMtu = ok s₀.upper.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.upper.second))
    (run : Reach (stackShapeT lm ipMem tcpMem udpMem)
      (chainApi (chainApi (pairApi (tcpHostApiOn tcpMem deviceMtu) (udpApi udpMem))))
      (pairBackUp (fun _ _ => True) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms
        linkCfg.upward_notices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        linkArenas.owed_up.val.length deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
      (FictionetSpec.Ip.Ipv4IdentificationCounted (IpLayerTop.ipIdCounter ipCfg))
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val ipLimits.slots.val)
      IpLayerHost.ipChoices
    let r₃ := TcpLayerTopJoin.openResolutionForm (TcpProtoSpec.HostCalls.tcpHostConfig tcpMem tcpCfg tcpArenas.rows) deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udpMem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpProtoSpec.HostCalls.tcpReading
        r₄ Udp.Host.udpResolutionReading ipUpRouted s.upper.upper.first_number s.upper.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  intro r₁ r₂ r₃ v4 v6 s4 r₄
  have hmtu := (LinkEffect.link_new_device_mtu lm.mem linkCfg linkArenas medium linkAddr
    linkSources deviceMtu _ startLink).2
  obtain ⟨Rel₁, start₁, m₁, linkShape⟩ := LinkLayerTop.link_rel_of_deps lm linkCfg linkArenas medium linkAddr
    linkSources deviceMtu s₀.lower startLink LinkLayerNdBridge.topDeps
  have hand₁ := StackTcpHandOff.link_hands_v6_ok (Rel := Rel₁) _ _ _ _ _ _ _ _ _ _ deviceMtu (fun _ _ _ r => m₁.kept r)
  obtain ⟨groups4', groups6', Rel₂, rel₂Eq, start₂, m₂, ipCalls⟩ := IpLayerTop.ip_meets_rfc_join ipMem hA4 hA6 hR4 hR6 hSl hRe hMs
    hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6 s₀.upper.lower startIp
  rw [ipBackUp_eq_pairBack] at m₂
  have networkResolution : JoinResolution lm.takes (ipTakes ipMem) (fun s h => ∃ l, Rel₁ s l h)
      (fun s h => ∃ l, Rel₂ s l h) (fun _ => True) := by
    rw [rel₂Eq]
    exact link_ip_resolution ipMem linkShape _ ipCfg addrs4.val groups4' groups6' _ _
  have hmin := LinkEffect.link_new_device_mtu_min lm.mem linkCfg linkArenas medium linkAddr
    linkSources deviceMtu _ startLink
  have start₃ := TcpLayerTopStart.tcp_new_inv_plus_keyed tcpMem hTBuf hTRuns hTRows hTOwed tcpCfg
    tcpArenas tcpKey tcp₀ tcp₁ startTcp cookieKey deviceMtu installed _ onDevice (Or.inr ⟨hmin, hmtu⟩)
  let laws : TcpLayerTopInv.TcpStorageLaws tcpMem := ⟨hTBuf, hTRuns, hTRows, hTOwed⟩
  let Rel₃ := TcpLayerTopJoin.OpenResolutionRel tcpMem laws (TcpProtoSpec.HostCalls.tcpHostConfig tcpMem tcpCfg tcpArenas.rows) tcpKey cookieKey deviceMtu
  have cleared := ((TcpLayerTopJoin.RowsUntagged.on_cookie_key
    (TcpLayerTop.RowsUntagged.of_new hTRows startTcp) installed).on_device onDevice)
  have openStart : Rel₃ _ [] [] :=
    .start start₃ cleared (TcpTop.new_rowRuns laws startTcp installed onDevice)
  have m₃ := meetsRfc_strengthen_sizedDown_noUnit
    (TcpLayerTopJoin.tcp_meets_open_resolution (settled := fun _ _ => False) (laws := laws) (config := (TcpProtoSpec.HostCalls.tcpHostConfig tcpMem tcpCfg tcpArenas.rows))
      (key := tcpKey) (cookieKey := cookieKey) (deviceMtu := deviceMtu)) tcpReading_down_len
  have q₃ := StackTcpQuiet.tcp_learns_quiet_of (mem := tcpMem)
    (I := fun state history => ∃ log, Rel₃ state log history) (valid := fun _ => True)
    (fun ⟨log, r⟩ => ⟨log, r.with_too_big none⟩) (fun _ _ _ => trivial)
  have hand₂ := StackTcpHandOff.ip_hands_transport_evidence (Rel := Rel₂) (fun _ _ _ r => IpLayerTop.kept_anyIds4 (m₂.kept r)) deviceMtu
  obtain ⟨c, n, facts, hfacts, -, -, ⟨q₀, tagged₀, start₄⟩, m₄raw⟩ := UdpLayerTop.udp_meets_rfc_with_relation
    udpMem hUM hUP hURows udpCfg udpHost udpArenas s₀.upper.upper.second startUdp
  subst hfacts
  have m₄ := meetsRfc_strengthen_sizedDown_noUnit m₄raw udpReading_down_len
  let udpFacts := Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6 udpHost.size4_max udpHost.size6_max
    udpCfg.payload_bytes udpHost.ephemeral_key
    (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
    fictionet_layer_udp.ephemeral_draw
  have q₄ := UdpLayerTop.udp_resolution_learns_quiet (mem := udpMem) (c := c) (n := n)
    (facts := udpFacts) (valid := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
  have udpRows : UdpLayerSim.RowsOk udpMem.fictionet_corelayerRowsSelf_RowsSocketInst := by
    obtain ⟨agree, write, past, noneBack⟩ := hURows
    exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩
  have transportResolution : JoinResolution (ipTakes ipMem) (transportsT tcpMem udpMem)
      (fun s h => ∃ l, Rel₂ s l h)
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h)
        (fun s h => ∃ l q tagged, UdpLayerTop.StableCallRel udpMem c udpFacts n s l h q tagged))
      (fun _ => True) := by
    apply JoinResolution.pairUpper
    · rintro _ _ ⟨log, related⟩
      rw [rel₂Eq] at related
      obtain ⟨token, next, took, advanced⟩ := related.take_failed_v6
      exact ⟨token, next, took, log, rel₂Eq.symm ▸ advanced⟩
    · intro _ _
      rfl
    · rintro ip next _ _ _ now token _ taken _ related
      have read := IpEffect.ip_take_failed_v6_effect ipMem ip
      change (ipTakes ipMem).LayerInst.take_failed_v6 ip = _ at read
      rw [read] at taken
      have answer := (Prod.mk.inj (Library.ok_inj taken)).1
      have nonzero : token ≠ 0#u128 := by
        split at answer
        · cases answer
        · rename_i live
          obtain rfl := Option.some.inj answer
          exact live
      exact TcpLayerTopJoin.tcp_resolution_failed now token nonzero related
    · intro _ _ _ _ _ now token _ _ _ related
      exact UdpLayerTop.udp_resolution_failed (.of_chain hUM) (.of_chain hUP) udpRows now token related
  have outerResolution := JoinResolution.chainUpper
    (tells := ipTold ipMem) (learns := transportsLearn tcpMem udpMem)
    (lo₀ := lm.takes) (lo := ipTakes ipMem) (up := transportsT tcpMem udpMem)
    (I₀ := fun s h => ∃ l, Rel₁ s l h)
    (I₁ := fun s h => Unlessoned ipLessonCall ipLessonAnswer (fun s h => ∃ l, Rel₂ s l h) s h ∧
      FromBelow (StackTcpHandOff.linkV6Ok deviceMtu) h)
    (I₂ := PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h)
      (fun s h => ∃ l q tagged, UdpLayerTop.StableCallRel udpMem c udpFacts n s l h q tagged))
    (okT := fun _ => True)
    (fun related => networkResolution.takeFailed related)
    (fun request related => networkResolution.resolving request related)
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, -, -, -, -, j, jp⟩ :=
    stack_reach_joined_below m₁ m₂ m₃ m₄ hand₁ hand₂
      (fun t pr rq hd _ h => IpLayerPads.pads_nothing ipMem t pr rq hd trivial h)
      (fun t pr rq hd _ h => TcpLayerTop.pads_nothing tcpMem t pr rq hd trivial h)
      (UdpLayerTop.pads_nothing udpMem _) ipUpRouted_total
      (stack_bounds_le_usize_max deviceMtu hmtu) (fun _ _ => rfl) (fun _ _ => rfl)
      (ip_lessons ipMem (okT := fun _ => True) (valid := fun _ => True)
        (I := fun s h => ∃ l, Rel₂ s l h) (LearnsQuiet.pair q₃ q₄) (ip_told_rec (okT := fun _ => True) (valid := fun _ => True) m₂))
      (JoinLessons.of_stutter (ipTransportsLearn_stutter ipMem tcpMem udpMem))
      (transports_calls ipMem tcpMem udpMem) (link_ipTransports_calls ipMem tcpMem udpMem)
      transportResolution outerResolution run start₁ start₂ openStart ⟨q₀, tagged₀, start₄⟩
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j, jp⟩

end StackHeadlineJoin

#print axioms StackHeadlineJoin.iface_reach_joined_real
#print axioms StackHeadlineJoin.stack_reach_joined_real
#print axioms StackHeadlineJoin.iface_reach_joined_open_api
#print axioms StackHeadlineJoin.stack_reach_joined_open_api
