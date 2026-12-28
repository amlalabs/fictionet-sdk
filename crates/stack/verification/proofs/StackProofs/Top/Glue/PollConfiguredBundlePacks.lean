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

#print axioms silent_chronology_of_kept_nil
#print axioms ip_hands_udp_evidence_of_kept
end StackGlue.Poll
