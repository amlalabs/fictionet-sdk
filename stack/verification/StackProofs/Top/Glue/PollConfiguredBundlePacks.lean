import StackProofs.Top.Glue.PollIpExpireStep
import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Lemmas.StackStorageSliceVec
import IpLayer.Lemmas.SpecFields.Coherent
import IpLayer.Top.Join.V6UpFromBelow
import TcpLayer.Top.Join.ResolutionCallbacks
import UdpLayer.Top.Join.ReportPullResolution

/-! # Dependency packs and boundary-lesson combinators for configured poll bundles

Defines the minimal per-layer dependency packs (`LinkBundlePack`,
`LinkSilentAdvance`, `IpBundlePack`, `UdpBundlePack`) and the combined boundary
package (`ConfiguredBoundaryPack`) used to build `ParametricJoinedBundle` at
concrete interface and socket-set constructors, together with generic
combinators deriving UDP `LearnsQuiet`, IP-to-transport arrival evidence
(`HandsOff`), inner and outer `JoinResolution`, and full
`ConfiguredBoundaryPack` from any evolving Link, IP, and UDP packs paired with
the fixed-MTU TCP relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (linkMem ipMem)
open StackDriven.Prepare (ipTakes networkTakes transportsTakes networkTold transportsLearns)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Minimal per-layer dependency packs and boundary package -/

/-- Minimal Link-layer pack for building `ParametricJoinedBundle` at a starting
Link state `link` and fixed device IP MTU `deviceMtu`. -/
structure LinkBundlePack (link : StackDriven.LinkState) (deviceMtu : U32) (E₁ : Type) where
  r₁ : Rfc E₁ _root_.Link.Calls.Below _root_.Link.Calls.Up
    _root_.Link.Calls.Above _root_.Link.Calls.Down
  Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop
  start₁ : Rel₁ link [] []
  m₁ : MeetsRfc linkTakes StackHeadlineJoin.linkApi r₁ _root_.Link.Calls.linkReading
    (_root_.Link.Calls.linkMaxFrameFor deviceMtu) (fun _ _ => True) RfcFormIpReading.ipBack
    Rel₁ _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu)
  resolving : ∀ {s l h} (rq : fictionet_interface_packets.Frame U32), Rel₁ s l h →
    ∃ token, linkTakes.LayerInst.resolving_v6 s rq = ok (token, s) ∧
      Rel₁ s l (h ++ token.toList.map fun t => Ev.resolving t.val)
  handsV6 : deviceMtu.val < 1280 →
    HandsOff (fun s h => ∃ l, Rel₁ s l h) (StackTcpHandOff.linkV6Ok deviceMtu)

/-- Explicit silent RFC chronology witness for native `Link.advance` from a
fresh `Link.new` state `link0` to `targetMs`. -/
structure LinkSilentAdvance {E₁ : Type}
    (r₁ : Rfc E₁ _root_.Link.Calls.Below _root_.Link.Calls.Up
      _root_.Link.Calls.Above _root_.Link.Calls.Down)
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop)
    (link0 : StackDriven.LinkState) (targetMs : U64) (es : List E₁) : Prop where
  rel : Rel₁ (LinkEffect.advancedLink link0 targetMs) es []
  below : es.flatMap r₁.below = []
  above : es.flatMap r₁.above = []
  up : es.flatMap r₁.up = []
  down : es.flatMap r₁.down = []
  latest : r₁.latest es = (LinkEffect.advancedLink link0 targetMs).now.val

/-- Minimal IP-layer pack for building `ParametricJoinedBundle` at a starting
IP state `ip` and fixed device IP MTU `deviceMtu`. -/
structure IpBundlePack (R MB : Usize) (ip : StackDriven.IpState R MB)
    (deviceMtu : U32) (E₂ : Type) where
  r₂ : Rfc E₂ FictionetSpec.Ip.Host.Whole.Below FictionetSpec.Ip.Host.Whole.Up
    FictionetSpec.Ip.Host.Whole.FromTransport FictionetSpec.Ip.Host.Whole.Down
  Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop
  start₂ : Rel₂ ip [] []
  m₂ : MeetsRfc (ipTakes R MB) (StackIpLessons.ipApi (ipMem R MB)) r₂ RfcFormIpReading.ipReading
    RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack
    (pairBack TcpProtoSpec.HostCalls.tcpBack) Rel₂
    (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true none
  expires₂ : IpExpireStep Rel₂
  deferredFor : ∀ {u u' l h now} (retry : layer.Retry),
    (ipTakes R MB).LayerInst.deferred u now = ok u' → Rel₂ u' l h →
    ∃ v, (ipTakes R MB).LayerInst.deferred_for u now retry = ok v ∧ Rel₂ v l h
  lowerProgress : ∀ {u l h}, Rel₂ u l h →
    ∃ v, (ipTakes R MB).LayerInst.lower_progress u = ok v ∧ Rel₂ v l h
  takeFailedV6 : ∀ {u l h}, Rel₂ u l h →
    ∃ o u', (ipTakes R MB).LayerInst.take_failed_v6 u = ok (o, u') ∧
      Rel₂ u' l (h ++ o.toList.map fun t => Ev.failedUp t.val)
  recordFailed : ∀ {u l h} (t : U128), Rel₂ u l h → Rel₂ u l (h ++ [.failed t.val])
  recordWaiting : ∀ {u l h now} (t : U128),
    Rel₂ u l (h ++ [.deferred (callTime now)]) →
    Rel₂ u l (h ++ [.waiting t.val, .deferred (callTime now)])
  v6FromBelow : deviceMtu.val < 1280 →
    ∀ {u l h pr dg a b}, Rel₂ u l h →
      (Ev.up (.record (.Upward (.Transport pr dg))) : PollIpEv) ∈ h →
      dg.endpoints = .V6 a b →
      ∃ bytes mc, (Ev.below (.Packet (.Ipv6 bytes mc)) : PollIpEv) ∈ h

/-- Minimal UDP-layer pack for building `ParametricJoinedBundle` at a starting
UDP state `u₀`, using the report-pull API and reading. -/
structure UdpBundlePack {UM U P Rows Addr : Type}
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (u₀ : fictionet_layer_udp.Udp UM U P Rows Addr) (E₄ : Type) where
  r₄ : Rfc E₄
    (Sum (Udp.Host.FromIp fictionet_interface_datagrams.IcmpMessage) Udp.Host.ResolutionInput)
    (Sum (Udp.Host.Up fictionet_interface_datagrams.IcmpMessage) Bool)
    (Sum Udp.Host.Call Unit)
    Udp.Host.ToIp
  Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
    List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop
  start₄ : Rel₄ u₀ [] []
  m₄ : MeetsRfc (StackHeadlineJoin.udpTakes udpMem)
    (UdpLayerTop.udpApiWithPull udpMem (StackDriven.udpApi udpMem))
    r₄ UdpLayerTop.udpPullReading Udp.maxLength
    TcpProtoSpec.HostCalls.tcpBack (fun _ _ => True) Rel₄
    (fun _ _ => True) (fun rq n => n = rq.payload.val) false (some Udp.Host.udpArrivalEvidence)
  keepsTooBig : ∀ {u l h}, Rel₄ u l h → Rel₄ { u with too_big := none } l h
  failedV6 : ∀ {u h} (now : U64) (token : U128), (∃ l, Rel₄ u l h) →
    ∃ u', (StackHeadlineJoin.udpTakes udpMem).LayerInst.failed_v6 u now token = ok u' ∧
      ∃ l, Rel₄ u' l (h ++ [.failed token.val])
  waitingV6 : ∀ {u₀ u h₀ h now hd} (token : U128),
    (∃ l, Rel₄ u₀ l h₀) →
    (StackHeadlineJoin.udpTakes udpMem).LayerInst.prepare u₀ now = ok (some hd, u) →
    (∃ a, hd.requested.destination = .V6 a) →
    (∃ l, Rel₄ u l h) →
    ∃ w d, (StackHeadlineJoin.udpTakes udpMem).LayerInst.waiting_for_v6 u token = ok w ∧
      (StackHeadlineJoin.udpTakes udpMem).LayerInst.deferred w now = ok d ∧
      ∃ l, Rel₄ d l (h ++ [.waiting token.val, .deferred (callTime now)])

/-- Combined cross-layer boundary lessons, retry operations, resolutions, and
transport handoff package for a four-layer configured bundle. -/
structure ConfiguredBoundaryPack
    (R MB : Usize) {TM UM TE UE B G C O U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) {E₁ E₂ E₃ E₄ : Type}
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop)
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop)
    (Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop)
    (Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop) : Prop where
  hand : HandsOff (ChainInv linkTakes (ipTakes R MB)
    (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
    (fun x => evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu)) x ∧
      evidenceOk (some Udp.Host.udpArrivalEvidence) x)
  joini : JoinLessons linkTakes (ipTakes R MB)
    StackHeadlineJoin.linkTold (StackHeadlineJoin.ipLearns (ipMem R MB))
    (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
    RfcFormIpReading.ipBack (pairBack TcpProtoSpec.HostCalls.tcpBack)
    (fun _ => True) (fun _ => False)
  join : JoinLessons (networkTakes R MB)
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
    (networkTold R MB)
    (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
    (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
    (pairBack TcpProtoSpec.HostCalls.tcpBack)
    (pairBackUp (fun _ _ => True) (fun _ _ => True))
    (fun _ => True) (fun _ => True)
  insideRetry : joini.Operations
  retries : join.Operations
  resi : JoinResolution linkTakes (ipTakes R MB)
    (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) (fun _ => True)
  res : JoinResolution (networkTakes R MB)
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
    (ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
    (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
    (fun _ => True)

/-! ## Section 2: Generic boundary-lesson and resolution combinators -/

/-- Any `Kept` witness at empty boundary history `[]` proves all four RFC
boundary projections (`below`, `above`, `up`, `down`) on `es` are empty. -/
theorem silent_chronology_of_kept_nil {E B U W D Bl Ab Rq Ur Rd Rf Q A N : Type}
    {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {es : List E}
    (hk : Kept r rd es ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N))) :
    es.flatMap r.below = [] ∧ es.flatMap r.above = [] ∧
    es.flatMap r.up = [] ∧ es.flatMap r.down = [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [tookBelow] using hk.below
  · simpa [tookAbove] using hk.above
  · have hu := hk.up
    simp only [ups, List.filterMap_nil, Rfc.madeUp] at hu
    exact List.forall₂_nil_left_iff.mp hu
  · have hd := hk.down
    simp only [downs, List.filterMap_nil, Rfc.madeDown] at hd
    exact List.forall₂_nil_left_iff.mp hd

/-- UDP's `TooBig` lesson read is quiet for any relation preserved by clearing
`too_big`. -/
theorem udp_learns_quiet_of {UM U P Rows Addr E₄ Q₄ A₄ : Type}
    {udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
    (keepsTooBig : ∀ {u l h}, Rel₄ u l h → Rel₄ { u with too_big := none } l h) :
    LearnsQuiet (StackHeadlineJoin.udpTakes udpMem) (UdpLayerTop.udpLearns udpMem)
      (fun u h => ∃ l, Rel₄ u l h) (fun _ => True)
      (fun u => u.too_big) (fun u => { u with too_big := none }) where
  learned _ := rfl
  keeps := fun ⟨l, hrel⟩ => ⟨l, keepsTooBig hrel⟩
  valid_of := fun _ _ => trivial
  held _ := rfl
  held_refused _ _ := rfl
  release := by
    intro s now k r done
    change ok s = ok r at done
    obtain rfl := Result.ok_injective done
    exact ⟨rfl, rfl⟩
  refused := by
    intro s now why r done
    change ok s = ok r at done
    obtain rfl := Result.ok_injective done
    exact ⟨rfl, rfl⟩

/-- Any IP relation whose `Kept` matches `RfcFormIpReading.ipReading` supplies
`Udp.Host.udpArrivalEvidence` for every record IP hands up. -/
theorem ip_hands_udp_evidence_of_kept {S E₂ : Type}
    {r₂ : Rfc E₂ FictionetSpec.Ip.Host.Whole.Below FictionetSpec.Ip.Host.Whole.Up
      FictionetSpec.Ip.Host.Whole.FromTransport FictionetSpec.Ip.Host.Whole.Down}
    {Rel₂ : S → List E₂ → List PollIpEv → Prop}
    (kept : ∀ {s l h}, Rel₂ s l h → Kept r₂ RfcFormIpReading.ipReading l h) :
    HandsOff (fun s h => ∃ l, Rel₂ s l h) (evidenceOk (some Udp.Host.udpArrivalEvidence)) := by
  rintro s h x ⟨l, hrel⟩ hmem
  have hup := (kept hrel).up
  have hin : Told.record x ∈ ups h := List.mem_filterMap.mpr ⟨_, hmem, rfl⟩
  obtain ⟨observed, -, hread⟩ := IpLayerTop.forall₂_left_mem hup hin
  cases x with
  | Upward value =>
    cases value with
    | Transport proto dg =>
      intro hord
      obtain ⟨hdel, hdir⟩ := RfcFormIpReading.ipReading_transport_delivery dg proto observed hread hord
      refine ⟨hdel, ?_⟩
      cases hend : dg.endpoints with
      | V4 _ _ => simp [Udp.Host.udpEndpointIsV6]
      | V6 src dst => exact fun _ => hdir src dst hend
    | Error proto err =>
      exact IpLayerCoherent.reading_of_coherent
        (IpLayerCoherent.ipReading_transport_error err proto observed hread)
  | ProbeDue _ _ => trivial

/-- Derive joint TCP and UDP arrival evidence from the IP history and IPv6
packet provenance. The boundary proof is independent of IP's call clock. -/
theorem ip_hands_transport_evidence_of_kept {R MB : Usize}
    {link : StackDriven.LinkState} {deviceMtu : U32} {E₁ E₂ : Type}
    {r₂ : Rfc E₂ FictionetSpec.Ip.Host.Whole.Below FictionetSpec.Ip.Host.Whole.Up
      FictionetSpec.Ip.Host.Whole.FromTransport FictionetSpec.Ip.Host.Whole.Down}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    (linkPack : LinkBundlePack link deviceMtu E₁)
    (kept : ∀ {s l h}, Rel₂ s l h → Kept r₂ RfcFormIpReading.ipReading l h)
    (v6FromBelow : deviceMtu.val < 1280 →
      ∀ {u l h pr dg a b}, Rel₂ u l h →
        (Ev.up (.record (.Upward (.Transport pr dg))) : PollIpEv) ∈ h →
        dg.endpoints = .V6 a b →
        ∃ bytes mc, (Ev.below (.Packet (.Ipv6 bytes mc)) : PollIpEv) ∈ h) :
    HandsOff (ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, linkPack.Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (fun x => evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu)) x ∧
        evidenceOk (some Udp.Host.udpArrivalEvidence) x) := by
  have hudp := ip_hands_udp_evidence_of_kept (Rel₂ := Rel₂) kept
  by_cases h1280 : 1280 ≤ deviceMtu.val
  · refine chainInv_handsOff (P := fun _ => True) (fun _ _ _ _ _ => trivial) ?_
    rintro s h x ⟨hi, -⟩ hmem
    refine ⟨?_, hudp s h x hi hmem⟩
    cases x with
    | Upward value =>
      cases value with
      | Transport _ dg =>
        cases hend : dg.endpoints with
        | V4 _ _ => simp [evidenceOk, TcpProtoSpec.HostCalls.tcpArrivalEvidence, hend]
        | V6 _ _ =>
          simp only [evidenceOk, TcpProtoSpec.HostCalls.tcpArrivalEvidence, hend,
            TcpProtoSpec.HostCalls.tcpV6Device]
          exact Or.inr h1280
      | Error _ _ => trivial
    | ProbeDue _ _ => trivial
  · have hlt : deviceMtu.val < 1280 := Nat.lt_of_not_ge h1280
    refine chainInv_handsOff (linkPack.handsV6 hlt) ?_
    rintro s h x ⟨⟨l, hrel⟩, hfb⟩ hmem
    refine ⟨?_, hudp s h x ⟨l, hrel⟩ hmem⟩
    cases x with
    | Upward value =>
      cases value with
      | Transport proto dg =>
        cases hend : dg.endpoints with
        | V4 _ _ => simp [evidenceOk, TcpProtoSpec.HostCalls.tcpArrivalEvidence, hend]
        | V6 a b =>
          obtain ⟨bytes, mc, hbelow⟩ := v6FromBelow hlt hrel hmem hend
          simp only [evidenceOk, TcpProtoSpec.HostCalls.tcpArrivalEvidence, hend,
            TcpProtoSpec.HostCalls.tcpV6Device]
          exact Or.inr (hfb _ hbelow bytes mc rfl)
      | Error _ _ => trivial
    | ProbeDue _ _ => trivial

/-- Derive `ParametricJoinedBundle.hand` (TCP and UDP arrival evidence on
`ChainInv linkTakes (ipTakes R MB)`) from `LinkBundlePack` and `IpBundlePack`.
When `1280 ≤ deviceMtu.val`, TCP arrival evidence holds unconditionally without
invoking `handsV6` or `v6FromBelow`. -/
theorem ip_hands_transport_evidence_of_packs {R MB : Usize}
    {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {deviceMtu : U32} {E₁ E₂ : Type}
    (linkPack : LinkBundlePack link deviceMtu E₁)
    (ipPack : IpBundlePack R MB ip deviceMtu E₂) :
    HandsOff (ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, linkPack.Rel₁ s l h) (fun s h => ∃ l, ipPack.Rel₂ s l h))
      (fun x => evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu)) x ∧
        evidenceOk (some Udp.Host.udpArrivalEvidence) x) :=
  ip_hands_transport_evidence_of_kept linkPack (fun h => ipPack.m₂.kept h) ipPack.v6FromBelow

/-- Inner Link-IP `JoinResolution` (`ParametricJoinedBundle.resi`) from
`LinkBundlePack` and `IpBundlePack`. -/
theorem network_join_resolution_of_packs {R MB : Usize}
    {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {deviceMtu : U32} {E₁ E₂ : Type}
    (linkPack : LinkBundlePack link deviceMtu E₁)
    (ipPack : IpBundlePack R MB ip deviceMtu E₂) :
    JoinResolution linkTakes (ipTakes R MB)
      (fun s h => ∃ l, linkPack.Rel₁ s l h) (fun s h => ∃ l, ipPack.Rel₂ s l h)
      (fun _ => True) where
  takeFailed := by
    rintro s h related
    exact ⟨none, s, rfl, by simpa using related⟩
  failed := by
    rintro _ _ _ s h _ token _ _ _ ⟨l, hrel⟩
    exact ⟨s, rfl, l, ipPack.recordFailed token hrel⟩
  resolving := by
    rintro s h request ⟨l, hrel⟩
    obtain ⟨token, read, after⟩ := linkPack.resolving request hrel
    exact ⟨token, s, read, l, after⟩
  waiting := by
    intro _ _ _ s next _ _ _ _ _ token _ _ _ deferred kept _ _ _
    obtain ⟨l, hrel⟩ := kept
    exact ⟨s, next, rfl, deferred, l, ipPack.recordWaiting token hrel⟩

/-- Outer network-to-transports `JoinResolution` (`ParametricJoinedBundle.res`)
for any `LinkBundlePack`, `IpBundlePack`, fixed-MTU TCP
`OpenResolutionRelWithSettle`, and `UdpBundlePack`. -/
theorem outer_join_resolution_of_packs {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {u₀ : fictionet_layer_udp.Udp UM U P Rows Addr} {E₁ E₂ E₄ : Type}
    (linkPack : LinkBundlePack link deviceMtu E₁)
    (ipPack : IpBundlePack R MB ip deviceMtu E₂)
    (udpPack : UdpBundlePack udp.fictionet_layer_udpmemoryMemoryInst u₀ E₄) :
    JoinResolution (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      (ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ l, linkPack.Rel₁ s l h) (fun s h => ∃ l, ipPack.Rel₂ s l h))
      (PairInv ipUpRouted
        (fun s h => ∃ l, TcpLayerTopJoin.OpenResolutionRelWithSettle
          tcp.fictionet_layer_tcpmemoryMemoryInst tcpLaws tcpCfg tcpKey cookieKey deviceMtu s l h)
        (fun s h => ∃ l, udpPack.Rel₄ s l h))
      (fun _ => True) := by
  have resi := network_join_resolution_of_packs linkPack ipPack
  apply JoinResolution.pairUpperResolving
  · intro _ _ related
    refine chain_take_failed (tells := linkTold) (learns := ipLearns (ipMem R MB)) ?_ related
    rintro _ _ ⟨l, hrel⟩
    obtain ⟨o, u', ht, hrel'⟩ := ipPack.takeFailedV6 hrel
    exact ⟨o, u', ht, l, hrel'⟩
  · intro _ _ request related
    exact chain_resolving (tells := linkTold) (learns := ipLearns (ipMem R MB))
      ipPack.m₂.lawful resi.resolving
      (fun _ rel => ⟨none, _, rfl, by simpa using rel⟩) request related
  · rintro _ _ _ _ _ now token _ took _ related
    have hnz := (link_ip_failed_token (ipMem R MB) linkTold (ipLearns (ipMem R MB)) took).2
    obtain ⟨_, related⟩ := related
    obtain ⟨next, _, run, after, -⟩ :=
      TcpLayerTopJoin.tcp_resolution_failed_with_settle now token hnz related
    exact ⟨next, run, _, after⟩
  · intro _ _ _ _ _ now token _ _ _ related
    exact udpPack.failedV6 now token related
  · intro _ _ _ _ _ _ _ _ _ hd token _ receipt _ before prepare ready _
    have hnz := (link_ip_resolution_token (ipMem R MB) linkTold (ipLearns (ipMem R MB))
      hd.requested receipt).1
    obtain ⟨_, ready⟩ := ready
    obtain ⟨marked, next, _, waited, deferred, after, -⟩ :=
      TcpLayerTopJoin.tcp_resolution_waiting_with_settle TcpLayerTopJoin.tcp_prepare_keeps
        token hnz before prepare ready
    exact ⟨marked, next, waited, deferred, _, after⟩
  · intro _ _ _ _ _ _ _ _ _ hd token _ receipt _ before prepare ready _
    have hv6 := link_ip_resolution_is_ipv6 (ipMem R MB) linkTold (ipLearns (ipMem R MB))
      hd.requested receipt
    exact udpPack.waitingV6 token before prepare hv6 ready

/-- Assemble the full `ConfiguredBoundaryPack` from `LinkBundlePack`,
`IpBundlePack`, fixed-MTU TCP `OpenResolutionRelWithSettle`, and `UdpBundlePack`. -/
theorem configured_boundary_pack_of_packs {R MB : Usize}
    {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {u₀ : fictionet_layer_udp.Udp UM U P Rows Addr} {E₁ E₂ E₄ : Type}
    (linkPack : LinkBundlePack link deviceMtu E₁)
    (ipPack : IpBundlePack R MB ip deviceMtu E₂)
    (udpPack : UdpBundlePack udp.fictionet_layer_udpmemoryMemoryInst u₀ E₄) :
    ConfiguredBoundaryPack R MB tcp udp deviceMtu linkPack.Rel₁ ipPack.Rel₂
      (TcpLayerTopJoin.OpenResolutionRelWithSettle
        tcp.fictionet_layer_tcpmemoryMemoryInst tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      udpPack.Rel₄ := by
  let tcpMem := tcp.fictionet_layer_tcpmemoryMemoryInst
  let udpMem := udp.fictionet_layer_udpmemoryMemoryInst
  have q₃ := StackTcpQuiet.tcp_learns_quiet_of (mem := tcpMem)
    (I := fun state history => ∃ log, TcpLayerTopJoin.OpenResolutionRelWithSettle
      tcpMem tcpLaws tcpCfg tcpKey cookieKey deviceMtu state log history)
    (valid := fun _ => True)
    (fun ⟨log, r⟩ => ⟨log, r.with_too_big none⟩) (fun _ _ _ => trivial)
  have q₄ := udp_learns_quiet_of (udpMem := udpMem) (Rel₄ := udpPack.Rel₄) udpPack.keepsTooBig
  exact
    { hand := ip_hands_transport_evidence_of_packs linkPack ipPack
      joini := link_ip_lessons (ipMem R MB)
      join := link_ip_lessons_below (ipMem R MB) (okT := fun _ => True) (valid := fun _ => True)
        (I₁ := fun s h => ∃ l, linkPack.Rel₁ s l h)
        (I := fun s h => ∃ l, ipPack.Rel₂ s l h)
        (LearnsQuiet.pair q₃ q₄)
        (ip_told_rec (okT := fun _ => True) (valid := fun _ => True) ipPack.m₂)
      insideRetry :=
        { want := link_want_retry
          defer := fun d ⟨l, hrel⟩ retry => by
            obtain ⟨v, hd, hrel'⟩ := ipPack.deferredFor retry d hrel
            exact ⟨v, hd, l, hrel'⟩
          progress := fun ⟨l, hrel⟩ => by
            obtain ⟨v, hp, hrel'⟩ := ipPack.lowerProgress hrel
            exact ⟨v, hp, l, hrel'⟩ }
      retries := linkIp_transports_calls (ipMem R MB) tcpMem udpMem
      resi := network_join_resolution_of_packs linkPack ipPack
      res := outer_join_resolution_of_packs linkPack ipPack udpPack }

#print axioms silent_chronology_of_kept_nil
#print axioms udp_learns_quiet_of
#print axioms ip_hands_udp_evidence_of_kept
#print axioms ip_hands_transport_evidence_of_kept
#print axioms ip_hands_transport_evidence_of_packs
#print axioms network_join_resolution_of_packs
#print axioms outer_join_resolution_of_packs
#print axioms configured_boundary_pack_of_packs

end StackGlue.Poll
