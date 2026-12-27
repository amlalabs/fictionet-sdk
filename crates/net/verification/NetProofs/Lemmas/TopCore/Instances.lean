import NetProofs.Lemmas.TopCore.StackOnTime
import LinkLayer.Top.Deps.MeetsRfc
import IpLayer.Top.Form.EvolvedStep

/-! # `NetTopCore`: the `net` stack's layer instances and RFC specifications -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open scoped TcpLayerTop

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

namespace NetTopCore

variable {R MB : Usize}


/-! ## 4. Concrete layer instances & RFC specifications of the `net` stack -/

abbrev netRouted :=
  fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted
    (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))

abbrev netLinkTakes :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
    LinkMem

def netLinkApi :
    Machines.Calls.Api ArrayLink
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer where
  call := fun s now q => fictionet_layer_link.Link.call LinkMem s now q
  admits := fun _ _ => True

def netLinkRfcOf (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (unreachableMs : U64) (upwardNotices : Usize)
    (routerPlaces : Nat) (deviceMtu : U32) :=
  _root_.Link.Calls.rfc
    (_root_.Link.Calls.linkLayerConfig address sources.nd
      (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
      fictionet_layer_link.nd.sample_from
      fictionet_layer_link.KEEP_MS
      unreachableMs
      upwardNotices
      fictionet_layer_link.nd.REACHABLE_TIME_MS
      routerPlaces
      deviceMtu)

def netLinkRfc (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (mtu : Usize) :=
  netLinkRfcOf medium address sources fictionet_layer_link.memory.Config.DEFAULT.unreachable_ms
    fictionet_layer_link.memory.Config.DEFAULT.upward_notices fictionet_layer_link.nd.ROUTERS6.val
    (UScalar.cast .U32 mtu)

/-- Exact signature of `LinkLayerNdBridge.link_meets_rfc_shaped` (definitionally equal):
`link_meets_rfc` with the relation the constructor established named. -/
abbrev LinkMeetsRfcProducer : Prop :=
  ∀ (config : fictionet_layer_link.memory.Config)
    (arenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32)
    (s₀ : ArrayLink),
    fictionet_layer_link.Link.new LinkMem config arenas medium address sources deviceMtu = ok (some s₀) →
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc netLinkTakes netLinkApi
        (netLinkRfcOf medium address sources config.unreachable_ms config.upward_notices
          (_root_.Link.Calls.linkRouterPlaces
            LinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
          deviceMtu)
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) ∧
      ((∃ c, Rel = Unlimited (LinkLayerTop.TopRel c)) ∨ (∃ c, Rel = Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c)) ∨
        (∃ c, Rel = Unlimited (LinkLayerBareIp.BareIpRel c)))

abbrev netIpTakes (R MB : Usize) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    (IpMem R MB)

/-- IP's own API in the net: `GET_MAXSIZES` (`Ip::max_sizes4`) and a transport's report of a path
it validated (`Ip::path_too_big`). -/
def netIpApi (R MB : Usize) :
    Machines.Calls.Api (ArrayIp R MB) RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer :=
  IpLayerTop.ipTransportApi (IpMem R MB)

/-- IP's rules in the net, with the IPv4 Identification rule `breaks` replaced by `keeps`
(`Whole.wholeExceptIds4`). -/
noncomputable def netIpRfcExceptIds4 (breaks : List (Nat × Nat × FictionetSpec.Ip.Ipv4Datagram) → Prop)
    (keeps : IpLayerTop.IdRule4) (mtu : Usize) (loopback : Bool) (ipv4Key : Std.Array U8 32#usize) :=
  let c := stackIpConfig mtu loopback ipv4Key
  FictionetSpec.Ip.Host.Whole.wholeExceptIds4 breaks keeps
    (RfcFormIpReading.ipHostsOf c.gateway4 c.gateway6 c.hop_limit c.mtu c.reassembly_timeout_ms c.loopback
      [] [] [] [] fictionet_layer_ip.reasm.SLOTS.val)
    IpLayerHost.ipChoices

/-- The rules the net's IP is proved against: it breaks RFC 6864 4.3 and keeps the counters' rule. -/
noncomputable abbrev netIpRfc (mtu : Usize) (loopback : Bool) (ipv4Key : Std.Array U8 32#usize) :=
  netIpRfcExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
    (FictionetSpec.Ip.Ipv4IdentificationCounted (IpLayerTop.ipIdCounter (stackIpConfig mtu loopback ipv4Key)))
    mtu loopback ipv4Key

/-- IP has places to put datagrams back together, so its rules in the net hold of the empty history. -/
theorem netIpRfc_recoverable_empty (mtu : Usize) (loopback : Bool) (ipv4Key : Std.Array U8 32#usize) :
    (netIpRfc mtu loopback ipv4Key).Recoverable [] 0 :=
  IpLayerTop.ip_recoverable_empty (stackIpConfig mtu loopback ipv4Key) _ (by
    change 0 < fictionet_layer_ip.reasm.SLOTS.val
    rw [IpEffect.reasm_SLOTS_eq]; decide)

abbrev netTcpTakes {M Bf Rn Rw Ow : Type}
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow) :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
    tmem

abbrev netUdpTakes {UX UM UP UR UAD : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    umem

def netUdpApi {UX UM UP UR UAD : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :
    Machines.Calls.Api (fictionet_layer_udp.Udp UX UM UP UR UAD)
      (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) where
  call := fun s now qy => do
    let (x, s', out') ← fictionet_layer_udp.Udp.call umem s now qy.1 qy.2
    ok ((x, out'), s')
  admits := fun _ _ => True

noncomputable def netUdpRfc {UX UM UP UR UAD : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD) :=
  let v4 := Udp.Host.readOr ((fun a => a.val) <$> umem.AddressListInst.ipv4 uarenas.addresses) []
  let v6 := Udp.Host.readOr ((fun a => a.val) <$> umem.AddressListInst.ipv6 uarenas.addresses) []
  let s4 := Udp.Host.readOr
    (fictionet_layer_udp.source4_of umem.AddressListInst uhost.source4 uarenas.addresses) uhost.source4
  Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
    (Udp.Host.udpLayerFacts s4 uhost.source6 v4 v6
      uhost.size4_max uhost.size6_max ucfg.payload_bytes uhost.ephemeral_key
      (Udp.Host.udpSlotCount umem.fictionet_corelayerRowsSelf_RowsSocketInst uarenas.rows)
      fictionet_layer_udp.ephemeral_draw)

theorem stack_bounds_fit (deviceMtu : U32) (hmtu : deviceMtu.val ≤ 65535) :
    _root_.Link.Calls.linkMaxFrameFor deviceMtu +
      (RfcFormIpReading.ipMaxPacketLen +
        max TcpProtoSpec.maxIpPayload Udp.maxLength) ≤ Usize.max := by
  have hmax := Usize.cMax_bound
  unfold _root_.Link.Calls.linkMaxFrameFor RfcFormIpReading.ipMaxPacketLen
    TcpProtoSpec.maxIpPayload Udp.maxLength
  scalar_tac

theorem max_payload_le_usize_max_tcp : TcpProtoSpec.maxIpPayload ≤ Usize.max := by
  have hmax := Usize.cMax_bound
  unfold TcpProtoSpec.maxIpPayload
  scalar_tac

theorem max_payload_le_usize_max_udp : Udp.maxLength ≤ Usize.max := by
  have hmax := Usize.cMax_bound
  unfold Udp.maxLength
  scalar_tac

end NetTopCore
