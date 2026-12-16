import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollConfiguredBoundaryLessons

/-! # Admitted-clock boundary pack, four-layer bundle, and ceiling `LayerJoin` laws

Builds the unconditional boundary laws (`JoinLessons`, `JoinResolution`,
`ConfiguredBoundaryLaws`) directly from `IpAdmittedClockSpec` (touching only
`kept`, `call`, and the clock-free `header` decision), defines
`AdmittedClockJoinedBundle`, `AdmittedOuterChainInv`, `AdmittedLayerStatesLive`,
and the fixed-tick `OuterChainInvAtIpCeiling T`, and instantiates the existing
`LayerJoin.chain_lawful` and `LayerJoin.chain_answers` at `okT := fun now => now = T`
over the unmodified native stack operations. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes networkTakes networkTold transportsTakes transportsLearns)

set_option autoImplicit false

namespace StackGlue.Poll

section AdmittedBoundaryPack

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ E₂ B₂ U₂ W₂ D₂ E₃ Q₃ A₃ E₄ Q₄ A₄ : Type}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : IpSend U32 Unit → Nat → Prop} {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {okT : U64 → Prop}
variable {headerGuard : Option (StackDriven.IpState R MB → Prop)}

/-- Telling IP a `TooBig` uses ONLY `IpAdmittedClockSpec.call` (unconditional for
arbitrary `now`, never touching `arrive`/`prepare`/`wrap`). -/
theorem ip_told_rec_of_admitted
    (spec : IpAdmittedClockSpec R MB r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂ headerGuard)
    {valid : fictionet_interface_datagrams.TooBig → Prop} :
    ∀ {s h now x}, okT now → (∃ l, Rel₂ s l h) → valid x →
      ∃ s' q a, (ipTold (ipMem R MB)).told s now x = ok s' ∧
        (∃ l, Rel₂ s' l (h ++ [.above (.call q), .up (.answer a)])) ∧
        ipLessonCall q = true ∧ ipLessonAnswer a = true := by
  rintro s h now x - ⟨l, rel⟩ -
  obtain ⟨ans, s', es, hcall, rel', -⟩ := spec.call now (.pathTooBig x) trivial rel
  change (do let written ← Ip.path_too_big (ipMem R MB) s now x; ok (.taken, written)) =
    ok (ans, s') at hcall
  obtain ⟨w, hptb, hret⟩ := Library.bind_ok_inv hcall
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hret
  exact ⟨w, .pathTooBig x, .taken, hptb, ⟨_, rel'⟩, rfl, rfl⟩

/-- Outer Network-Transports `JoinLessons` from `IpAdmittedClockSpec` (uses ONLY
`spec.call`). -/
theorem admitted_configured_join
    (spec : IpAdmittedClockSpec R MB r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂ headerGuard)
    (tcpW : TcpBoundaryWitness tcp.fictionet_layer_tcpmemoryMemoryInst Rel₃)
    (udpW : UdpBoundaryWitness udp.fictionet_layer_udpmemoryMemoryInst Rel₄) :
    JoinLessons (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      (networkTold R MB)
      (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      (Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (ipTakes R MB)
          (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp (fun _ _ => True) (fun _ _ => True))
      okT (fun _ => True) :=
  link_ip_lessons_below (ipMem R MB) (okT := okT) (valid := fun _ => True)
    (I₁ := fun s h => ∃ l, Rel₁ s l h) (I := fun s h => ∃ l, Rel₂ s l h)
    (configured_transports_learns_quiet
      tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst
      tcpW.keepsTooBig udpW.keepsTooBig)
    (ip_told_rec_of_admitted (okT := okT) (valid := fun _ => True) spec)

/-- Outer `Chain.resolving_v6` from `IpAdmittedClockSpec` (uses ONLY clock-free
`spec.header_decision`). -/
theorem admitted_configured_network_resolving
    (spec : IpAdmittedClockSpec R MB r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂ headerGuard)
    (linkW : LinkBoundaryWitness Rel₁)
    {s : Network R MB} {H} (rq : IpSend U32 Unit)
    (related : ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) s H) :
    ∃ token next, (networkTakes R MB).LayerInst.resolving_v6 s rq = ok (token, next) ∧
      ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) next
        (H ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨h₁, h₂, ⟨l₁, r₁⟩, ⟨l₂, r₂'⟩, lk, eb, ev, ed, eu, ea, eh, dk⟩ := related
  obtain ⟨so, prepared, ehd, relP, -, -⟩ := spec.header_decision rq r₂'
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem R MB) s.upper rq = ok (so, prepared) at ehd
  cases so with
  | Now inner =>
    obtain ⟨o, er, after⟩ := linkW.resolving inner.requested r₁
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
      StackEffect.Tx.linkMem s.lower inner.requested = ok (o, s.lower) at er
    refine ⟨o, { s with lower := s.lower, upper := prepared }, ?_, _, h₂, ⟨l₁, after⟩, ⟨l₂, relP⟩, ?_⟩
    · simp only [layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6, ehd, er,
        bind_ok, uncurry_apply_pair]
    cases o with
    | none => simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    | some t =>
      refine ⟨⟨?_, ?_, ?_, ?w⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?r, ?_⟩⟩
      case w => intro x hx; simp [lk.waiting hx]
      case r =>
        intro x hx; simp at hx
        rcases hx with hx | rfl
        · have hx' := dk.resolving hx; simp at hx'; rcases hx' with hx' | hx' <;> simp [hx']
        · simp
      all_goals simp [lk.up, lk.down, lk.failed, eb, ev, ed, eu, ea, eh, dk.lower, dk.upper, dk.failed]
  | Later =>
    refine ⟨none, { s with upper := prepared }, ?_, h₁, h₂, ⟨l₁, r₁⟩, ⟨l₂, relP⟩, ?_⟩
    · simp only [layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6, ehd,
        layer.Layer.resolving_v6.default, bind_ok, uncurry_apply_pair]
    · simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  | Never _ =>
    refine ⟨none, { s with upper := prepared }, ?_, h₁, h₂, ⟨l₁, r₁⟩, ⟨l₂, relP⟩, ?_⟩
    · simp only [layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6, ehd,
        bind_ok, uncurry_apply_pair]
    · simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)

/-- Outer Network-Transports `JoinResolution` from `IpAdmittedClockSpec`. -/
theorem admitted_configured_res
    (spec : IpAdmittedClockSpec R MB r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂ headerGuard)
    (linkW : LinkBoundaryWitness Rel₁) (ipW : IpBoundaryWitness R MB Rel₂)
    (tcpW : TcpBoundaryWitness tcp.fictionet_layer_tcpmemoryMemoryInst Rel₃)
    (udpW : UdpBoundaryWitness udp.fictionet_layer_udpmemoryMemoryInst Rel₄) :
    JoinResolution (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      (ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) okT := by
  apply JoinResolution.pairUpperResolving
  · intro _ _ related; exact configured_network_take_failed ipW related
  · intro _ _ rq related; exact admitted_configured_network_resolving spec linkW rq related
  · intro _ _ _ _ _ now token _ took _ related
    exact tcpW.failedV6 now token
      (StackHeadlineJoin.link_ip_failed_token (ipMem R MB) StackHeadlineJoin.linkTold
        (StackHeadlineJoin.ipLearns (ipMem R MB)) took).2 related
  · intro _ _ _ _ _ now token _ took _ related
    exact udpW.failedV6 now token
      (StackHeadlineJoin.link_ip_failed_token (ipMem R MB) StackHeadlineJoin.linkTold
        (StackHeadlineJoin.ipLearns (ipMem R MB)) took).2 related
  · intro _ _ _ _ _ _ _ _ _ hd token _ receipt before prepared ready _
    exact tcpW.waitingV6 token
      (StackHeadlineJoin.link_ip_resolution_token (ipMem R MB) StackHeadlineJoin.linkTold
        (StackHeadlineJoin.ipLearns (ipMem R MB)) hd.requested receipt).1 before prepared ready
  · intro _ _ _ _ _ _ _ _ _ hd token _ receipt before prepared ready _
    have ⟨nonzero, ipv6⟩ := StackHeadlineJoin.link_ip_resolution_token (ipMem R MB)
      StackHeadlineJoin.linkTold (StackHeadlineJoin.ipLearns (ipMem R MB)) hd.requested receipt
    exact udpW.waitingV6 token nonzero before prepared ipv6 ready

/-- Complete `ConfiguredBoundaryLaws` from `IpAdmittedClockSpec` (zero `arrive`,
`prepare`, or `wrap` requirement). -/
theorem admitted_configured_boundary_laws
    (spec : IpAdmittedClockSpec R MB r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂ headerGuard)
    (linkW : LinkBoundaryWitness Rel₁) (ipW : IpBoundaryWitness R MB Rel₂)
    (tcpW : TcpBoundaryWitness tcp.fictionet_layer_tcpmemoryMemoryInst Rel₃)
    (udpW : UdpBoundaryWitness udp.fictionet_layer_udpmemoryMemoryInst Rel₄) :
    ConfiguredBoundaryLaws R MB tcp udp bk₁ bk₂ Rel₁ Rel₂ Rel₃ Rel₄ okT where
  joini := configured_joini
  insideRetry := configured_insideRetry ipW
  join := admitted_configured_join spec tcpW udpW
  retries := configured_retries
  resi := configured_resi linkW ipW
  res := admitted_configured_res spec linkW ipW tcpW udpW

end AdmittedBoundaryPack

/-! ## Section 2: `AdmittedClockJoinedBundle`, ceiling outer invariant, and `LayerJoin` laws -/

/-- Four-layer joined-RFC bundle with admitted-clock IP (`IpAdmittedClockSpec`)
and standard `MeetsRfc` on Link, TCP, and UDP. Preserves `ParametricJoinedBundle`
untouched and accepts any `ParametricJoinedBundle` via `of_parametric`. -/
structure AdmittedClockJoinedBundle
    (R MB : Usize) {TM UM TE UE B G C O U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
    (a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃)
    (a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄)
    (r₁ : Rfc E₁ B₁ U₁ W₁ D₁) (rd₁ : PollLinkReading B₁ U₁ W₁ D₁) (b₁ : Nat)
    (bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop)
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop)
    (sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop)
    (sz₁d : fictionet_interface_frames.Device → Nat → Prop)
    (r₂ : Rfc E₂ B₂ U₂ W₂ D₂) (rd₂ : PollIpReading B₂ U₂ W₂ D₂) (b₂ : Nat)
    (bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop)
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop)
    (sz₂ : IpSend U32 Unit → Nat → Prop)
    (al₂ : Bool) (ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop))
    (r₃ : Rfc E₃ B₃ U₃ W₃ D₃) (rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃) (b₃ : Nat)
    (Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop)
    (al₃ : Bool) (ev₃ : Option (PollIpUp → Prop))
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄) (rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄) (b₄ : Nat)
    (Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop)
    (al₄ : Bool) (ev₄ : Option (PollIpUp → Prop))
    (initial : Joined R MB TM UM B G C O U P Rows Addr)
    (headerGuard : Option (StackDriven.IpState R MB → Prop) := none) : Prop where
  m₁ : MeetsRfc linkTakes StackHeadlineJoin.linkApi r₁ rd₁ b₁ (fun _ _ => True) bk₁ Rel₁ sz₁ sz₁d
  m₂ : IpAdmittedClockSpec R MB r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂ headerGuard
  m₃ : MeetsRfc (StackHeadlineJoin.tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst) a₃ r₃ rd₃ b₃
    bk₂ (fun _ _ => True) Rel₃ (fun _ _ => True) sz₂ al₃ ev₃
  m₄ : MeetsRfc (StackHeadlineJoin.udpTakes udp.fictionet_layer_udpmemoryMemoryInst) a₄ r₄ rd₄ b₄
    bk₂ (fun _ _ => True) Rel₄ (fun _ _ => True) sz₂ al₄ ev₄
  hand₁ : HandsOff (fun s h => ∃ l, Rel₁ s l h) (evidenceOk ev₂)
  hand : HandsOff (ChainInv linkTakes (ipTakes R MB)
    (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
    (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x)
  p₂ : PadsNothing (ipTakes R MB) (fun t => ∃ l h, Rel₂ t l h)
  p₃ : PadsNothing (StackHeadlineJoin.tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst)
    (fun t => ∃ l h, Rel₃ t l h)
  p₄ : PadsNothing (StackHeadlineJoin.udpTakes udp.fictionet_layer_udpmemoryMemoryInst)
    (fun t => ∃ l h, Rel₄ t l h)
  hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max
  joini : JoinLessons linkTakes (ipTakes R MB)
    StackHeadlineJoin.linkTold (StackHeadlineJoin.ipLearns (ipMem R MB))
    (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
    bk₁ (pairBack bk₂) (fun _ => True) (fun _ => False)
  join : JoinLessons (networkTakes R MB)
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
    (networkTold R MB)
    (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
    (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
    (pairBack bk₂) (pairBackUp (fun _ _ => True) (fun _ _ => True))
    (fun _ => True) (fun _ => True)
  insideRetry : joini.Operations
  retries : join.Operations
  resi : JoinResolution linkTakes (ipTakes R MB)
    (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) (fun _ => True)
  res : JoinResolution (networkTakes R MB)
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
    (ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
    (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True)
  start₁ : Rel₁ initial.lower.lower [] []
  start₂ : Rel₂ initial.lower.upper [] []
  start₃ : Rel₃ initial.upper.first [] []
  start₄ : Rel₄ initial.upper.second [] []

section AdmittedBundleLaws

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "BundleAt" => fun (guard : Option (StackDriven.IpState R MB → Prop)) =>
  AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
  r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
  r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial guard
local notation "Bundle" => BundleAt none

variable {headerGuard : Option (StackDriven.IpState R MB → Prop)}

/-- Honest lift from any unguarded `ParametricJoinedBundle` to `AdmittedClockJoinedBundle`. -/
theorem AdmittedClockJoinedBundle.of_parametric
    (bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial) : Bundle where
  m₁ := bundle.m₁
  m₂ := IpAdmittedClockSpec.of_meetsRfc bundle.m₂
  m₃ := bundle.m₃
  m₄ := bundle.m₄
  hand₁ := bundle.hand₁
  hand := bundle.hand
  p₂ := bundle.p₂
  p₃ := bundle.p₃
  p₄ := bundle.p₄
  hb := bundle.hb
  joini := bundle.joini
  join := bundle.join
  insideRetry := bundle.insideRetry
  retries := bundle.retries
  resi := bundle.resi
  res := bundle.res
  start₁ := bundle.start₁
  start₂ := bundle.start₂
  start₃ := bundle.start₃
  start₄ := bundle.start₄

/-- Unindexed outer chain invariant for `AdmittedClockJoinedBundle`. -/
def AdmittedOuterChainInv (bundle : BundleAt headerGuard) (s : Layers) : Prop :=
  let _ := bundle
  ∃ H, ChainInv (networkTakes R MB) (transportsTakes Tcp Udp)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
    (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
    s H

/-- Live per-layer state bundle unpacked from `AdmittedOuterChainInv`. -/
structure AdmittedLayerStatesLive (bundle : BundleAt headerGuard) (s : Layers) : Prop where
  outerInv : AdmittedOuterChainInv bundle s
  unpacked : ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
    Rel₁ s.lower.lower g₁ h₁ ∧ Rel₂ s.lower.upper g₂ h₂ ∧
    Rel₃ s.upper.first g₃ h₃ ∧ Rel₄ s.upper.second g₄ h₄ ∧
    Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
    JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
      s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H

theorem admittedLayerStatesLive_of_outerChainInv {bundle : BundleAt headerGuard} {s : Layers}
    (inv : AdmittedOuterChainInv bundle s) : AdmittedLayerStatesLive bundle s := by
  refine ⟨inv, ?_⟩
  obtain ⟨_, -, H, ⟨hC', ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, lk₁, -, -, -, eu, ea, eh₁, -, -⟩, rfl⟩,
    ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk, -, -, -, -, -, -⟩ := inv
  have nl : losts hC' = [] := by
    rcases eh₁ with e | ⟨⟨t, n, b, t', e⟩, -⟩
    · exact e
    · exact absurd e (link_arrive_ne_held StackHeadlineJoin.arrayLinkMem t n b t')
  refine ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨bundle.m₁.kept rel₁, bundle.m₂.kept rel₂, lk₁.records⟩,
    ⟨bundle.m₂.kept rel₂, bundle.m₃.kept rel₃, bundle.m₄.kept rel₄, ⟨?_, ?_⟩, mg⟩⟩
  · rw [← lk.up, ups_unlesson, ups_unlesson, ← eu, outs_of_losts _ nl]
  · rw [← lk.down, aboves_unlesson, aboves_unlesson, ea]

theorem admittedLayerStatesLive_start {bundle : BundleAt headerGuard} :
    AdmittedLayerStatesLive bundle initial := by
  have hStart : ChainInv (networkTakes R MB) (transportsTakes Tcp Udp)
      (Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (ipTakes R MB)
          (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      initial [] :=
    ⟨[], [], ⟨[], ⟨[], [], ⟨[], bundle.start₁⟩, ⟨[], bundle.start₂⟩, Linked.nil, rfl, rfl,
      rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩, rfl⟩,
      ⟨[], [], ⟨[], bundle.start₃⟩, ⟨[], bundle.start₄⟩, .nil⟩, Linked.nil, rfl, rfl, rfl, rfl,
      rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  exact admittedLayerStatesLive_of_outerChainInv ⟨[], hStart⟩

/-- Fixed-tick outer chain invariant carrying `IpRelAtCeiling Rel₂ T` inside the
Link-IP chain. Entered at poll start from `LowerStackReady.ipClock` + `T.val < U64.max`
and exited back to unindexed `AdmittedOuterChainInv` at poll end. -/
def OuterChainInvAtIpCeiling (bundle : BundleAt headerGuard) (T : U64) (s : Layers) : Prop :=
  let _ := bundle
  ∃ H, ChainInv (networkTakes R MB) (transportsTakes Tcp Udp)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T)))
    (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
    s H

theorem OuterChainInvAtIpCeiling.of_outer_of_callTime {bundle : BundleAt headerGuard} {T : U64} {s : Layers}
    (inv : AdmittedOuterChainInv bundle s) (hClock : s.lower.upper.host.now.val ≤ callTime T) :
    OuterChainInvAtIpCeiling bundle T s := by
  obtain ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, hL, hI, hRest1⟩, hEq⟩, hUp, hRest⟩ := inv
  exact ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, hL, ⟨hI, hClock⟩, hRest1⟩, hEq⟩, hUp, hRest⟩

theorem OuterChainInvAtIpCeiling.of_outer_of_cap {bundle : BundleAt headerGuard} {T : U64} {s : Layers}
    (inv : AdmittedOuterChainInv bundle s)
    (hClock : s.lower.upper.host.now.val ≤ T.val) (hCap : T.val < U64.max) :
    OuterChainInvAtIpCeiling bundle T s :=
  OuterChainInvAtIpCeiling.of_outer_of_callTime inv
    (by rw [callTime_eq_val_of_lt_max hCap]; exact hClock)

theorem OuterChainInvAtIpCeiling.to_outer {bundle : BundleAt headerGuard} {T : U64} {s : Layers}
    (inv : OuterChainInvAtIpCeiling bundle T s) :
    AdmittedOuterChainInv bundle s := by
  obtain ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, hL, ⟨hI, _⟩, hRest1⟩, hEq⟩, hUp, hRest⟩ := inv
  exact ⟨H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, hL, hI, hRest1⟩, hEq⟩, hUp, hRest⟩

theorem OuterChainInvAtIpCeiling.to_layerStatesLive {bundle : BundleAt headerGuard} {T : U64} {s : Layers}
    (inv : OuterChainInvAtIpCeiling bundle T s) :
    AdmittedLayerStatesLive bundle s :=
  admittedLayerStatesLive_of_outerChainInv (OuterChainInvAtIpCeiling.to_outer inv)

private theorem chainInv_ipCeiling_to_base {T : U64} {s : Network R MB} {H}
    (inv : ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T) s H) :
    ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) s H ∧
      s.upper.host.now.val ≤ callTime T := by
  obtain ⟨h₁, h₂, hL, ⟨hI, hclk⟩, hRest⟩ := inv
  exact ⟨⟨h₁, h₂, hL, hI, hRest⟩, hclk⟩

private theorem chainInv_ipCeiling_of_base {T : U64} {s : Network R MB} {H}
    (inv : ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) s H)
    (hclk : s.upper.host.now.val ≤ callTime T) :
    ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T) s H := by
  obtain ⟨h₁, h₂, hL, hI, hRest⟩ := inv
  exact ⟨h₁, h₂, hL, ⟨hI, hclk⟩, hRest⟩

theorem network_told_eq {s s' : Network R MB} {now : U64} {x}
    (h : (networkTold R MB).told s now x = ok s') :
    ∃ u', Ip.path_too_big (ipMem R MB) s.upper now x = ok u' ∧ s' = { s with upper := u' } := by
  change (do let u' ← Ip.path_too_big (ipMem R MB) s.upper now x; ok { s with upper := u' }) = ok s' at h
  obtain ⟨u', hu', h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact ⟨u', hu', rfl⟩

theorem network_release_eq {s s' : Network R MB} {now : U64} {k}
    (h : (networkTakes R MB).HoldsInst.release s now k = ok s') :
    ∃ u', (ipTakes R MB).HoldsInst.release s.upper now k = ok u' ∧ s' = { s with upper := u' } := by
  change (do let u' ← (ipTakes R MB).HoldsInst.release s.upper now k; ok { s with upper := u' }) = ok s' at h
  obtain ⟨u', hu', h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact ⟨u', hu', rfl⟩

private theorem heldOn_network_ipCeiling_to_base {T : U64} {s : Network R MB} {h} {now : U64}
    (held : HeldOn (networkTakes R MB) (pairBack bk₂)
      (Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T)))
      s h now) :
    HeldOn (networkTakes R MB) (pairBack bk₂)
      (Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
      s h now ∧ s.upper.host.now.val ≤ callTime T := by
  have toBase : ∀ {t k}, Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T)) t k →
      Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)) t k :=
    fun ⟨hC, hc, heq⟩ => ⟨hC, (chainInv_ipCeiling_to_base hc).1, heq⟩
  have hClk : s.upper.host.now.val ≤ callTime T := by
    obtain ⟨s', hrel, ⟨_, hc, _⟩⟩ := held.drop
    obtain ⟨u', hu', rfl⟩ := network_release_eq hrel
    have hr := IpLayerTop.release_host (ipMem R MB) s.upper s.upper.host now none (fun _ _ => by simp)
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release (ipMem R MB) s.upper now none = ok u' at hu'
    rw [hu', bind_ok] at hr
    have hHost : u'.host = s.upper.host := by simpa using congrArg Ip.host (Library.ok_inj hr)
    have hle := (chainInv_ipCeiling_to_base hc).2
    simpa [hHost] using hle
  refine ⟨⟨?_, ?_⟩, hClk⟩
  · obtain ⟨s', er, hi⟩ := held.drop; exact ⟨s', er, toBase hi⟩
  · obtain ⟨o, eo, ko⟩ := held.held
    refine ⟨o, eo, fun x hx => ?_⟩
    obtain ⟨⟨s', er, hi⟩, kr⟩ := ko x hx
    exact ⟨⟨s', er, toBase hi⟩, fun why hw =>
      let ⟨k', ek, s'', er', hi'⟩ := kr why hw; ⟨k', ek, s'', er', toBase hi'⟩⟩

/-- Inner Link-IP `JoinCalls` lifted to `IpRelAtCeiling Rel₂ T`. -/
theorem AdmittedClockJoinedBundle.innerJoinCallsAt (bundle : BundleAt headerGuard) (T : U64) :
    JoinCalls linkTakes.LayerInst (ipTakes R MB).LayerInst (IpRelAtCeiling Rel₂ T) where
  want := bundle.insideRetry.want
  defer := fun hDef ⟨rel, hclk⟩ retry =>
    let ⟨v, hrun, rel'⟩ := bundle.insideRetry.defer hDef rel retry
    ⟨v, hrun, rel', by rw [ip_deferred_for_keeps_now hrun, ← ip_deferred_keeps_now hDef]; exact hclk⟩
  progress := fun ⟨rel, hclk⟩ =>
    let ⟨v, hrun, rel'⟩ := bundle.insideRetry.progress rel
    ⟨v, hrun, rel', by rw [ip_lower_progress_keeps_now hrun]; exact hclk⟩

/-- Inner Link-IP `JoinResolution` lifted to `IpRelAtCeiling Rel₂ T` at `okT := fun now => now = T`. -/
theorem AdmittedClockJoinedBundle.innerResAt (bundle : BundleAt headerGuard) (T : U64) :
    JoinResolution linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T) (fun now => now = T) where
  takeFailed := bundle.resi.takeFailed
  failed := fun token h1 h2 _ ⟨rel, hclk⟩ =>
    let ⟨u', hrun, rel'⟩ := bundle.resi.failed token h1 h2 trivial rel
    ⟨u', hrun, rel', by
      change ok _ = ok u' at hrun; cases Library.ok_inj hrun; exact hclk⟩
  resolving := bundle.resi.resolving
  waiting := fun token h1 h2 hDef ⟨rel', hclk'⟩ ⟨rel0, _⟩ hPrep ⟨rel, _⟩ =>
    let ⟨w, d, hWait, hDefW, relD⟩ := bundle.resi.waiting token h1 h2 hDef rel' rel0 hPrep rel
    ⟨w, d, hWait, hDefW, relD, by
      change ok _ = ok w at hWait; cases Library.ok_inj hWait
      rw [ip_deferred_keeps_now hDefW, ← ip_deferred_keeps_now hDef]; exact hclk'⟩

/-- Outer Network-Transports `JoinLessons` lifted to `IpRelAtCeiling Rel₂ T` at
`okT := fun now => now = T` (`T.val < U64.max`). -/
theorem AdmittedClockJoinedBundle.outerJoinLessonsAt (bundle : BundleAt headerGuard) (T : U64) (hCap : T.val < U64.max) :
    JoinLessons (networkTakes R MB) (transportsTakes Tcp Udp)
      (networkTold R MB) (transportsLearns Tcp Udp)
      (Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T)))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp (fun _ _ => True) (fun _ _ => True))
      (fun now => now = T) (fun _ => True) := by
  have hT : callTime T = T.val := callTime_eq_val_of_lt_max hCap
  refine ⟨⟨⟨bundle.join.learned, ?_⟩, ?_, fun _ held => bundle.join.held trivial held⟩,
    fun _ hL hR hi => bundle.join.compat trivial hL hR hi⟩
  · rintro l h now x hnow ⟨hC, hc, heq⟩ hv
    subst now
    obtain ⟨hcBase, hclk⟩ := chainInv_ipCeiling_to_base hc
    obtain ⟨l', htold, ⟨hC', hc', heq'⟩⟩ := bundle.join.told trivial ⟨hC, hcBase, heq⟩ hv
    obtain ⟨u', hptb, rfl⟩ := network_told_eq htold
    exact ⟨_, htold, hC', chainInv_ipCeiling_of_base hc'
      (hT.symm ▸ ip_path_too_big_clock_le hptb (hT ▸ hclk) le_rfl), heq'⟩
  · rintro l l' h h' now x k hnow held hrel ⟨hC', hc', heq'⟩ hv
    subst now
    obtain ⟨heldBase, hclk⟩ := heldOn_network_ipCeiling_to_base held
    obtain ⟨l₁, l₂, htold, hrel', ⟨hC2, hc2, heq2⟩⟩ :=
      bundle.join.release trivial heldBase hrel ⟨hC', (chainInv_ipCeiling_to_base hc').1, heq'⟩ hv
    obtain ⟨u₁, hptb, rfl⟩ := network_told_eq htold
    obtain ⟨u₂, hrelIp, rfl⟩ := network_release_eq hrel'
    have hclk1 : u₁.host.now.val ≤ T.val := ip_path_too_big_clock_le hptb (hT ▸ hclk) le_rfl
    exact ⟨_, _, htold, hrel', hC2, chainInv_ipCeiling_of_base hc2
      (hT.symm ▸ ip_release_clock_le hrelIp hclk1 le_rfl), heq2⟩

/-- Outer Network-Transports `JoinResolution` lifted to `IpRelAtCeiling Rel₂ T` at
`okT := fun now => now = T`. -/
theorem AdmittedClockJoinedBundle.outerResAt (bundle : BundleAt headerGuard) (T : U64) :
    JoinResolution (networkTakes R MB) (transportsTakes Tcp Udp)
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (fun now => now = T) where
  takeFailed := fun {s _} inv => by
    obtain ⟨invBase, hclk⟩ := chainInv_ipCeiling_to_base inv
    obtain ⟨o, l', htake, inv'⟩ := bundle.res.takeFailed invBase
    have hnowEq : l'.upper.host.now = s.upper.host.now := by
      dsimp only [networkTakes, chainT] at htake
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.take_failed_v6 at htake
      obtain ⟨⟨o1, u1⟩, hu1, htake⟩ := Library.bind_ok_inv htake
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at htake
      obtain ⟨_, rfl⟩ := htake
      exact congrArg (·.now) (ip_take_failed_v6_keeps_now hu1)
    exact ⟨o, l', htake, chainInv_ipCeiling_of_base inv' (by rw [hnowEq]; exact hclk)⟩
  failed := fun token inv htake _ hU =>
    bundle.res.failed token (chainInv_ipCeiling_to_base inv).1 htake trivial hU
  resolving := fun {s _} rq inv => by
    obtain ⟨invBase, hclk⟩ := chainInv_ipCeiling_to_base inv
    obtain ⟨o, l', hres, inv'⟩ := bundle.res.resolving rq invBase
    have hnowEq : l'.upper.host.now = s.upper.host.now := by
      dsimp only [networkTakes, chainT] at hres
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6 at hres
      obtain ⟨⟨so, u1⟩, hhdr, hres⟩ := Library.bind_ok_inv hres
      simp only [Std.uncurry_apply_pair] at hres
      have hu1 : u1 = s.upper := ip_header_keeps_ip hhdr
      cases so with
      | Now inner =>
        obtain ⟨⟨o1, l1⟩, _, hres⟩ := Library.bind_ok_inv hres
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hres
        obtain ⟨_, rfl⟩ := hres; simp [hu1]
      | Later =>
        obtain ⟨⟨o1, u2⟩, hru, hres⟩ := Library.bind_ok_inv hres
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hres
        obtain ⟨_, rfl⟩ := hres
        change ok _ = ok (o1, u2) at hru
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hru
        simp [hu1]
      | Never _ =>
        simp only [ok.injEq, Prod.mk.injEq] at hres
        obtain ⟨_, rfl⟩ := hres; simp [hu1]
    exact ⟨o, l', hres, chainInv_ipCeiling_of_base inv' (by rw [hnowEq]; exact hclk)⟩
  waiting := fun token inv hres hDef hU' hU0 hPrep hU =>
    bundle.res.waiting token (chainInv_ipCeiling_to_base inv).1 hres hDef hU' hU0 hPrep hU

/-- Instantiated inner Link-IP `Lawful` at `okT := fun now => now = T`, reusing
`LayerJoin.chain_lawful` verbatim on the unmodified native `networkTakes R MB`. -/
theorem AdmittedClockJoinedBundle.networkLawfulAt (bundle : Bundle) (T : U64) (hCap : T.val < U64.max) :
    Lawful (networkTakes R MB) (chainApi (ipApi (ipMem R MB))) (b₁ + b₂)
      (fun _ _ => True) (pairBack bk₂)
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T))
      sz₂ sz₁d (fun now => now = T)
      (ChainInside linkTakes (ipTakes R MB) (fun _ _ => False) (fun _ _ => False)) :=
  chain_lawful (tells := StackHeadlineJoin.linkTold) (learns := StackHeadlineJoin.ipLearns (ipMem R MB))
    (StackHeadlineJoin.link_ip_lessons (ipMem R MB) (okT := fun now => now = T)).toHeldLessons
    (bundle.innerJoinCallsAt T) (bundle.innerResAt T)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₁.lawful)
    (Answers.weaken_okT (fun _ _ => trivial) bundle.m₁.answers)
    (bundle.m₂.lawfulAt T hCap)
    (fun s prepared rq hd ⟨_, ⟨l, rel⟩, _⟩ h => bundle.p₂ s prepared rq hd ⟨l, _, rel⟩ h)
    (Nat.le_trans (Nat.le_add_right _ _) bundle.hb) bundle.hand₁

/-- Link and IP can replay the prefix and lower sends with exact histories.
Lower preparation uses the Link header law. Network want uses only the IP
header decision, which is total at the ceiling. -/
theorem AdmittedClockJoinedBundle.networkLawfulAtWithoutHeader
    (bundle : BundleAt headerGuard) (T : U64) (hCap : T.val < U64.max) :
    Lawful (networkTakes R MB) (chainApi (ipApi (ipMem R MB))) (b₁ + b₂)
      (fun _ _ => True) (pairBack bk₂)
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T))
      sz₂ sz₁d (fun now => now = T)
      (ChainInside linkTakes (ipTakes R MB) (fun _ _ => False) (fun _ _ => False))
      (fun _ => True) (some (fun _ => False)) := by
  let tell := StackHeadlineJoin.linkTold
  let learn := StackHeadlineJoin.ipLearns (ipMem R MB)
  let lessons := StackHeadlineJoin.link_ip_lessons (ipMem R MB) (okT := fun now => now = T)
    (I₁ := fun s h => ∃ l, Rel₁ s l h) (I₂ := IpRelAtCeiling Rel₂ T)
    (backM := bk₁) (backU := pairBack bk₂)
  let link := Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₁.lawful
  let linkAnswers := Answers.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₁.answers
  let ip := bundle.m₂.lawfulAtWithoutHeader T hCap
  have decision : ∀ {s h} (rq : IpSend U32 Unit), IpRelAtCeiling Rel₂ T s h →
      ∃ offer prepared, (ipTakes R MB).LayerInst.header s rq = ok (offer, prepared) ∧
        IpRelAtCeiling Rel₂ T prepared h := by
    rintro s h rq ⟨⟨log, rel⟩, ceiling⟩
    obtain ⟨offer, prepared, ran, kept, _, _⟩ := bundle.m₂.header_decision rq rel
    exact ⟨offer, prepared, ran, ⟨log, kept⟩, ip_header_keeps_ip ran ▸ ceiling⟩
  refine ⟨chain_arrive lessons.toHeldLessons link linkAnswers ip bundle.hand₁,
    chain_pull lessons.toHeldLessons.toLessons (bundle.innerResAt T) link linkAnswers ip bundle.hand₁,
    chain_call ip, fun _ _ impossible => impossible.elim,
    chain_want_of_header_decision (tells := tell) (learns := learn) link ip decision,
    chain_prepare (tells := tell) (learns := learn) (bundle.innerJoinCallsAt T) (bundle.innerResAt T)
      link ip (Nat.le_trans (Nat.le_add_right _ _) bundle.hb), ?_, chain_wake link ip⟩
  rintro s h ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩
  obtain ⟨next, ran, kept⟩ := ip.unblocked i₂
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
    (ipMem R MB) s.upper = ok next at ran
  exact ⟨{ s with upper := next },
    by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.unblocked, ran],
    h₁, h₂, i₁, kept, lk, eb, ev, ed, eu, ea, eh, dk⟩

/-- Instantiated inner Link-IP `Answers` at `okT := fun now => now = T`, reusing
`LayerJoin.chain_answers` verbatim on the unmodified native `networkTakes R MB`. -/
theorem AdmittedClockJoinedBundle.networkAnswersAt (bundle : BundleAt headerGuard) (T : U64) (hCap : T.val < U64.max) :
    Answers (networkTakes R MB) (pairBack bk₂)
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T))
      (fun now => now = T) :=
  chain_answers (tells := StackHeadlineJoin.linkTold) (learns := StackHeadlineJoin.ipLearns (ipMem R MB))
    (StackHeadlineJoin.link_ip_lessons (ipMem R MB) (okT := fun now => now = T))
    (bundle.innerResAt T)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₁.lawful)
    (Answers.weaken_okT (fun _ _ => trivial) bundle.m₁.answers)
    (bundle.m₂.lawfulAtWithoutHeader T hCap) (bundle.m₂.answersAt T hCap) bundle.hand₁

/-- Instantiated outer four-layer `Lawful` at `okT := fun now => now = T`, reusing
`LayerJoin.chain_lawful` and `LayerJoin.pair_lawful` verbatim on the unmodified native stack. -/
theorem AdmittedClockJoinedBundle.outerLawfulAt (bundle : Bundle) (T : U64) (hCap : T.val < U64.max) :
    Lawful
      (chainT (transportsTakes Tcp Udp) (networkTakes R MB) (networkTold R MB) (transportsLearns Tcp Udp))
      (chainApi (pairApi a₃ a₄)) (b₁ + b₂ + max b₃ b₄)
      (fun _ _ => True) (pairBackUp (fun _ _ => True) (fun _ _ => True))
      (ChainInv (networkTakes R MB) (transportsTakes Tcp Udp)
        (Unlessoned ipLessonCall ipLessonAnswer
          (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T)))
        (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)))
      (pairSized (fun _ _ => True) (fun _ _ => True)) sz₁d (fun now => now = T)
      (ChainInside (networkTakes R MB) (transportsTakes Tcp Udp)
        (ChainInside linkTakes (ipTakes R MB) (fun _ _ => False) (fun _ _ => False))
        (PairInside (StackHeadlineJoin.tcpTakes Tcp) (StackHeadlineJoin.udpTakes Udp)
          (fun _ _ => False) (fun _ _ => False))) :=
  let hC := bundle.networkLawfulAt T hCap
  let haC := bundle.networkAnswersAt T hCap
  let hP := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  let handAt : HandsOff
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T))
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x) :=
    fun s h x hc hup => bundle.hand s h x (chainInv_ipCeiling_to_base hc).1 hup
  chain_lawful (bundle.outerJoinLessonsAt T hCap).toHeldLessons bundle.retries
    ((bundle.outerResAt T).unlessoned ipLessonCall ipLessonAnswer)
    hC.unlessoned haC.unlessoned hP (pair_padsNothing bundle.p₃.ofRel bundle.p₄.ofRel)
    bundle.hb handAt.unlessoned

/-- Instantiated outer four-layer `Answers` at `okT := fun now => now = T`, reusing
`LayerJoin.chain_answers` and `LayerJoin.pair_answers` verbatim on the unmodified native stack. -/
theorem AdmittedClockJoinedBundle.outerAnswersAt (bundle : BundleAt headerGuard) (T : U64) (hCap : T.val < U64.max) :
    Answers
      (chainT (transportsTakes Tcp Udp) (networkTakes R MB) (networkTold R MB) (transportsLearns Tcp Udp))
      (pairBackUp (fun _ _ => True) (fun _ _ => True))
      (ChainInv (networkTakes R MB) (transportsTakes Tcp Udp)
        (Unlessoned ipLessonCall ipLessonAnswer
          (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T)))
        (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)))
      (fun now => now = T) :=
  let hC := bundle.networkLawfulAtWithoutHeader T hCap
  let haC := bundle.networkAnswersAt T hCap
  let hP := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  let haP := pair_answers (num := ipUpRouted)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₄.lawful)
    (Answers.weaken_okT (fun _ _ => trivial) bundle.m₃.answers)
    (Answers.weaken_okT (fun _ _ => trivial) bundle.m₄.answers)
    ipUpRouted_total
  let handAt : HandsOff
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ T))
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x) :=
    fun s h x hc hup => bundle.hand s h x (chainInv_ipCeiling_to_base hc).1 hup
  chain_answers (bundle.outerJoinLessonsAt T hCap)
    ((bundle.outerResAt T).unlessoned ipLessonCall ipLessonAnswer)
    hC.unlessoned haC.unlessoned hP haP handAt.unlessoned

/-- Replay one native outer arrival at the prefix clock ceiling. No
transport header is consulted by this native operation. -/
theorem AdmittedClockJoinedBundle.outerArriveAtCeiling
    (bundle : BundleAt headerGuard) (tick : U64) (bounded : tick.val < U64.max)
    {s : Layers} {frame : Slice U8}
    (live : OuterChainInvAtIpCeiling bundle tick s)
    {result next} (ran : StackGlue.ifaceArrive Tcp Udp R MB s tick { bytes := frame } =
      ok (result, next)) : OuterChainInvAtIpCeiling bundle tick next := by
  obtain ⟨_, initial⟩ := live
  have net := bundle.networkLawfulAtWithoutHeader tick bounded
  have transport := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (okT' := fun now => now = tick) (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (okT' := fun now => now = tick) (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  have hand : HandsOff
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ tick))
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x) :=
    fun s h x hc hup => bundle.hand s h x (chainInv_ipCeiling_to_base hc).1 hup
  have nonHeld := iface_arrive_ne_held Tcp Udp ran
  obtain ⟨a, written, native, _, kept⟩ :=
    chain_arrive (bundle.outerJoinLessonsAt tick bounded).toHeldLessons net.unlessoned
      (bundle.networkAnswersAt tick bounded).unlessoned transport hand.unlessoned tick rfl
      { bytes := frame } trivial initial
  change StackGlue.ifaceArrive Tcp Udp R MB s tick { bytes := frame } = ok (a, written) at native
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans ran)
  rcases kept with ⟨_, reached, _⟩ | ⟨_, reached⟩
  · exact ⟨_, reached nonHeld⟩
  · exact ⟨_, reached⟩

/-- Replay one native outer pull at the prefix clock ceiling. No
transport header is consulted by this native operation. -/
theorem AdmittedClockJoinedBundle.outerPullAtCeiling
    (bundle : BundleAt headerGuard) (tick : U64) (bounded : tick.val < U64.max)
    {s : Layers}
    (live : OuterChainInvAtIpCeiling bundle tick s)
    {result next} (ran : (chainT (transportsTakes Tcp Udp) (networkTakes R MB)
      (networkTold R MB) (transportsLearns Tcp Udp)).pull s tick =
      ok (result, next)) : OuterChainInvAtIpCeiling bundle tick next := by
  obtain ⟨_, initial⟩ := live
  have net := bundle.networkLawfulAtWithoutHeader tick bounded
  have transport := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (okT' := fun now => now = tick) (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (okT' := fun now => now = tick) (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  have hand : HandsOff
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtCeiling Rel₂ tick))
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x) :=
    fun s h x hc hup => bundle.hand s h x (chainInv_ipCeiling_to_base hc).1 hup
  obtain ⟨answer, written, native, kept⟩ :=
    chain_pull (bundle.outerJoinLessonsAt tick bounded).toHeldLessons.toLessons
      ((bundle.outerResAt tick).unlessoned ipLessonCall ipLessonAnswer) net.unlessoned
      (bundle.networkAnswersAt tick bounded).unlessoned transport hand.unlessoned tick rfl initial
  change (chainT (transportsTakes Tcp Udp) (networkTakes R MB)
      (networkTold R MB) (transportsLearns Tcp Udp)).pull s tick = ok (answer, written) at native
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans ran)
  exact ⟨_, kept⟩

end AdmittedBundleLaws

#print axioms ip_told_rec_of_admitted
#print axioms admitted_configured_join
#print axioms admitted_configured_network_resolving
#print axioms admitted_configured_res
#print axioms admitted_configured_boundary_laws
#print axioms AdmittedClockJoinedBundle.of_parametric
#print axioms admittedLayerStatesLive_of_outerChainInv
#print axioms admittedLayerStatesLive_start
#print axioms OuterChainInvAtIpCeiling.of_outer_of_callTime
#print axioms OuterChainInvAtIpCeiling.of_outer_of_cap
#print axioms OuterChainInvAtIpCeiling.to_outer
#print axioms OuterChainInvAtIpCeiling.to_layerStatesLive
#print axioms AdmittedClockJoinedBundle.innerJoinCallsAt
#print axioms AdmittedClockJoinedBundle.innerResAt
#print axioms AdmittedClockJoinedBundle.outerJoinLessonsAt
#print axioms AdmittedClockJoinedBundle.outerResAt
#print axioms AdmittedClockJoinedBundle.networkLawfulAt
#print axioms AdmittedClockJoinedBundle.networkLawfulAtWithoutHeader
#print axioms AdmittedClockJoinedBundle.networkAnswersAt
#print axioms AdmittedClockJoinedBundle.outerLawfulAt
#print axioms AdmittedClockJoinedBundle.outerAnswersAt
#print axioms AdmittedClockJoinedBundle.outerArriveAtCeiling
#print axioms AdmittedClockJoinedBundle.outerPullAtCeiling

end StackGlue.Poll
