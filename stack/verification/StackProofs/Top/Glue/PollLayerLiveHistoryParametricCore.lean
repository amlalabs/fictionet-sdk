import StackProofs.Top.Glue.PollLayerLiveHistoryCore
import StackProofs.Top.Glue.PollLowerIdle
import StackProofs.Top.Glue.PollIpExpireStep
import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollUdpRetryNetwork
import StackProofs.Top.Glue.PollEntryAcquireSpec

/-! API-parametric reach-to-layer-invariant extraction and transfer across
typed poll egress receipts (`LowerCall`, `TurnStepJoinedByRows`,
`TurnHistoryOutcome`, and `EgressCursor`).

Parametric over any transport API pair `(a₃, a₄)` with `MeetsRfc`,
`JoinLessons`, and `JoinResolution`, supporting both base
`chainApi (pairApi a₃ a₄)` and `chainScheduleApi (networkTakes R MB) ...`, plus
pre-commit `chain_lower_prepare_none` transfer without requiring `chainScheduleApi`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (networkTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Layer boundary event/reading abbreviations and parametric bundle -/

abbrev PollIpUp :=
  fictionet_interface_datagrams.Up
    (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))

abbrev PollIpRefusal :=
  layer.PairRefusal PollIpUp
    (fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)))

abbrev PollLinkEv :=
  Ev (fictionet_interface_frames.Wire (Slice U8))
    (fictionet_interface_packets.ToIp (Slice U8))
    (fictionet_interface_packets.Frame U32)
    fictionet_interface_packets.Taken
    fictionet_interface_frames.Device
    fictionet_interface_frames.Device
    fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer
    fictionet_interface_datagrams.SendRefusal

abbrev PollIpEv :=
  Ev (fictionet_interface_packets.ToIp (Slice U8))
    PollIpUp
    (fictionet_interface_datagrams.IpSend U32 Unit)
    PollIpRefusal
    (fictionet_interface_packets.Frame U32)
    fictionet_interface_packets.Taken
    RfcFormIpReading.IpCall
    RfcFormIpReading.IpAnswer
    fictionet_interface_datagrams.SendRefusal

abbrev PollTcpEv (Q₃ A₃ : Type) :=
  Ev PollIpUp
    (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
      fictionet_interface_streams.tcp.TcpError)
    layer.NoUnit fictionet_interface_streams.tcp.TcpError
    (fictionet_interface_datagrams.IpSend U32 Unit)
    (fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)))
    Q₃ A₃ fictionet_interface_datagrams.SendRefusal

abbrev PollUdpEv (Q₄ A₄ : Type) :=
  Ev PollIpUp
    (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)
    layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError
    (fictionet_interface_datagrams.IpSend U32 Unit)
    (fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)))
    Q₄ A₄ fictionet_interface_datagrams.SendRefusal

abbrev PollLinkReading (B₁ U₁ W₁ D₁ : Type) :=
  Reading B₁ U₁ W₁ D₁
    (Took (fictionet_interface_frames.Wire (Slice U8)) fictionet_interface_datagrams.SendRefusal)
    (Told (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)
    (Asked (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_packets.LinkCall)
    (Item fictionet_interface_frames.Device fictionet_interface_frames.Device)

abbrev PollIpReading (B₂ U₂ W₂ D₂ : Type) :=
  Reading B₂ U₂ W₂ D₂
    (Took (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_datagrams.SendRefusal)
    (Told PollIpUp RfcFormIpReading.IpAnswer fictionet_interface_datagrams.SendRefusal)
    (Asked (fictionet_interface_datagrams.IpSend U32 Unit) PollIpRefusal RfcFormIpReading.IpCall)
    (Item (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken)

abbrev PollTcpReading (B₃ U₃ W₃ D₃ Q₃ A₃ : Type) :=
  Reading B₃ U₃ W₃ D₃
    (Took PollIpUp fictionet_interface_datagrams.SendRefusal)
    (Told (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
      fictionet_interface_streams.tcp.TcpError) A₃ fictionet_interface_datagrams.SendRefusal)
    (Asked layer.NoUnit fictionet_interface_streams.tcp.TcpError Q₃)
    (Item (fictionet_interface_datagrams.IpSend U32 Unit)
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))

abbrev PollUdpReading (B₄ U₄ W₄ D₄ Q₄ A₄ : Type) :=
  Reading B₄ U₄ W₄ D₄
    (Took PollIpUp fictionet_interface_datagrams.SendRefusal)
    (Told (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage) A₄ fictionet_interface_datagrams.SendRefusal)
    (Asked layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError Q₄)
    (Item (fictionet_interface_datagrams.IpSend U32 Unit)
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))

/-- Parametric four-layer joined-RFC witness bundle over the interface chain
`Chain (Chain Link Ip) (Pair Tcp Udp)`, parametric over the transport APIs
`(a₃, a₄)` and independent of any particular scheduler alphabet. -/
structure ParametricJoinedBundle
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
    (sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop)
    (al₂ : Bool) (ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop))
    (r₃ : Rfc E₃ B₃ U₃ W₃ D₃) (rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃) (b₃ : Nat)
    (Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop)
    (al₃ : Bool) (ev₃ : Option (PollIpUp → Prop))
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄) (rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄) (b₄ : Nat)
    (Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop)
    (al₄ : Bool) (ev₄ : Option (PollIpUp → Prop))
    (initial : Joined R MB TM UM B G C O U P Rows Addr) : Prop where
  m₁ : MeetsRfc linkTakes StackHeadlineJoin.linkApi r₁ rd₁ b₁
    (fun _ _ => True) bk₁ Rel₁ sz₁ sz₁d
  m₂ : MeetsRfc (StackDriven.Prepare.ipTakes R MB) (StackIpLessons.ipApi (ipMem R MB)) r₂ rd₂ b₂
    bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂
  m₃ : MeetsRfc (StackHeadlineJoin.tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst) a₃ r₃ rd₃ b₃
    bk₂ (fun _ _ => True) Rel₃ (fun _ _ => True) sz₂ al₃ ev₃
  m₄ : MeetsRfc (StackHeadlineJoin.udpTakes udp.fictionet_layer_udpmemoryMemoryInst) a₄ r₄ rd₄ b₄
    bk₂ (fun _ _ => True) Rel₄ (fun _ _ => True) sz₂ al₄ ev₄
  hand₁ : HandsOff (fun s h => ∃ l, Rel₁ s l h) (evidenceOk ev₂)
  hand : HandsOff (ChainInv linkTakes (StackDriven.Prepare.ipTakes R MB)
    (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
    (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x)
  p₂ : PadsNothing (StackDriven.Prepare.ipTakes R MB) (fun t => ∃ l h, Rel₂ t l h)
  p₃ : PadsNothing (StackHeadlineJoin.tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst)
    (fun t => ∃ l h, Rel₃ t l h)
  p₄ : PadsNothing (StackHeadlineJoin.udpTakes udp.fictionet_layer_udpmemoryMemoryInst)
    (fun t => ∃ l h, Rel₄ t l h)
  /-- TCP's call for text that waits, which a poll makes when the device is full, crosses no boundary. -/
  textWaits : ∀ {s s' : fictionet_layer_tcp.Tcp TM B G C O} {h} {now : U64}, (∃ l, Rel₃ s l h) →
    fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst s now = ok s' → ∃ l, Rel₃ s' l h
  /-- TCP's timers, which a poll runs when the device is full, cross no boundary. -/
  runTimers : ∀ {s s' : fictionet_layer_tcp.Tcp TM B G C O} {h} {now : U64}, (∃ l, Rel₃ s l h) →
    fictionet_layer_tcp.Tcp.run_timers tcp.fictionet_layer_tcpmemoryMemoryInst s now = ok s' → ∃ l, Rel₃ s' l h
  hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max
  joini : JoinLessons linkTakes (StackDriven.Prepare.ipTakes R MB)
    StackHeadlineJoin.linkTold (StackHeadlineJoin.ipLearns (ipMem R MB))
    (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
    bk₁ (pairBack bk₂) (fun _ => True) (fun _ => False)
  join : JoinLessons (networkTakes R MB)
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
    (StackDriven.Prepare.networkTold R MB)
    (StackDriven.Prepare.transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (StackDriven.Prepare.ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
    (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
    (pairBack bk₂) (pairBackUp (fun _ _ => True) (fun _ _ => True))
    (fun _ => True) (fun _ => True)
  insideRetry : joini.Operations
  retries : join.Operations
  resi : JoinResolution linkTakes (StackDriven.Prepare.ipTakes R MB)
    (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) (fun _ => True)
  res : JoinResolution (networkTakes R MB)
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
    (ChainInv linkTakes (StackDriven.Prepare.ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
    (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True)
  expires₂ : IpExpireStep Rel₂
  start₁ : Rel₁ initial.lower.lower [] []
  start₂ : Rel₂ initial.lower.upper [] []
  start₃ : Rel₃ initial.upper.first [] []
  start₄ : Rel₄ initial.upper.second [] []

section Parametric

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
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
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

/-- Outer chain invariant of a `ParametricJoinedBundle` at a joined state `s`. -/
def OuterChainInv
    (bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial)
    (s : Joined R MB TM UM B G C O U P Rows Addr) : Prop :=
  let _ := bundle
  ∃ H, ChainInv (networkTakes R MB)
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (StackDriven.Prepare.ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
    (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
    s H

/-- The end of the overdue reassemblies keeps the outer history. -/
theorem OuterChainInv.expire
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : Joined R MB TM UM B G C O U P Rows Addr} {ip : StackDriven.IpState R MB} {tick : U64}
    (clock : s.lower.upper.host.now.val ≤ callTime tick)
    (ended : fictionet_layer_ip.Ip.expire (ipMem R MB) s.lower.upper tick = ok ip)
    (inv : OuterChainInv bundle s) : OuterChainInv bundle (joinedWithIp s ip) := by
  obtain ⟨H, hNet, hTrans, ⟨hC', lower, same⟩, upper, rest⟩ := inv
  exact ⟨H, hNet, hTrans,
    ⟨hC', chainInv_replace_upper lower fun _ live => IpExpireStep.ended bundle.expires₂ clock ended live, same⟩, upper, rest⟩

/-- Live per-layer state bundle at a joined point `s`: carries both the outer
`ChainInv` (enabling `chain_lower_prepare_none` without `chainScheduleApi`) and
unpacked existential per-layer logs, histories, `Joined`, and `JoinedPairRecorded`. -/
structure LayerStatesLive
    (bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial)
    (s : Joined R MB TM UM B G C O U P Rows Addr) : Prop where
  outerInv : OuterChainInv bundle s
  unpacked : ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
    Rel₁ s.lower.lower g₁ h₁ ∧
    Rel₂ s.lower.upper g₂ h₂ ∧
    Rel₃ s.upper.first g₃ h₃ ∧
    Rel₄ s.upper.second g₄ h₄ ∧
    Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
    JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
      s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H

/-- Unpack an outer `ChainInv` into full `LayerStatesLive`. -/
theorem layerStatesLive_of_outerChainInv
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : Joined R MB TM UM B G C O U P Rows Addr}
    (inv : OuterChainInv bundle s) :
    LayerStatesLive bundle s := by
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

/-- Assemble the initial joined history when internal constructor events
have already run and all four boundary histories are still empty. -/
theorem layerStatesLive_of_empty_boundary_histories
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : Joined R MB TM UM B G C O U P Rows Addr}
    (link : ∃ log, Rel₁ s.lower.lower log [])
    (ip : ∃ log, Rel₂ s.lower.upper log [])
    (tcpLive : ∃ log, Rel₃ s.upper.first log [])
    (udpLive : ∃ log, Rel₄ s.upper.second log []) :
    LayerStatesLive bundle s := by
  have hStart : ChainInv (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      (Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (StackDriven.Prepare.ipTakes R MB)
          (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      s [] :=
    ⟨[], [], ⟨[], ⟨[], [], link, ip, Linked.nil, rfl, rfl,
      rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩, rfl⟩,
      ⟨[], [], tcpLive, udpLive, .nil⟩, Linked.nil, rfl, rfl, rfl, rfl,
      rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  exact layerStatesLive_of_outerChainInv ⟨[], hStart⟩

/-- The concrete component start relations give the live joined starting point. -/
theorem layerStatesLive_start
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    : LayerStatesLive bundle initial :=
  layerStatesLive_of_empty_boundary_histories
    ⟨[], bundle.start₁⟩ ⟨[], bundle.start₂⟩ ⟨[], bundle.start₃⟩ ⟨[], bundle.start₄⟩

/-- A transport prepare at the reached pair supplies the IP payload size
for the returned offer. -/
theorem scheduled_transport_offer_sized_of_live
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {before : Joined R MB TM UM B G C O U P Rows Addr} {tick : U64}
    {ready : TransportPair TM UM B G C O U P Rows Addr}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (live : LayerStatesLive bundle before)
    (prepared : (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare before.upper tick =
      ok (some unit, ready)) :
    sz₂ unit.requested unit.len.val := by
  have transportLaws := pair_lawful (num := ipUpRouted) bundle.m₃.lawful bundle.m₄.lawful
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  obtain ⟨_, _, _, _, upperLive, _⟩ := live.outerInv
  obtain ⟨offer, _, _, ran, _, _, gave⟩ := transportLaws.prepare tick trivial upperLive
  have same := (Library.ok_pair_inj (ran.symm.trans prepared)).1
  subst offer
  exact (gave unit rfl).2.1

/-- Turn a staged emitter result into a scheduled send using the live
component histories to justify both slice lengths. -/
theorem scheduled_upper_send_of_live_emitter
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {before after : Joined R MB TM UM B G C O U P Rows Addr} {tick : U64} {total : Usize}
    {upperPrepared : TransportPair TM UM B G C O U P Rows Addr}
    {lowerPrepared : Network R MB}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {outer : layer.Header fictionet_interface_frames.Device}
    {input frame : Slice U8}
    (live : LayerStatesLive bundle before)
    (prepared : (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare before.upper tick =
      ok (some unit, upperPrepared))
    (header : (networkTakes R MB).LayerInst.header before.lower unit.requested =
      ok (.Now outer, lowerPrepared))
    (totalLen : total.val = outer.len.val + unit.len.val)
    (inputLen : input.length = max total.val outer.least.val)
    (emitted : StackDriven.Prepare.ifaceEmit tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB
      ⟨lowerPrepared, upperPrepared, .Upper outer.len unit.requested total⟩ tick input =
        ok (after, frame))
    (settled : after.pending = .Nothing) :
    ∃ room assembled, scheduledUpperSend (networkTakes R MB).LayerInst
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst before tick room assembled =
      ok (some (after, frame.val)) := by
  have networkLaws := chain_lawful bundle.joini.toHeldLessons bundle.insideRetry bundle.resi
    bundle.m₁.lawful bundle.m₁.answers bundle.m₂.lawful bundle.p₂.ofRel
    (Nat.le_trans (Nat.le_add_right _ _) bundle.hb) bundle.hand₁
  have transportLaws := pair_lawful (num := ipUpRouted) bundle.m₃.lawful bundle.m₄.lawful
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  obtain ⟨_, inv⟩ := live.outerInv
  obtain ⟨emitLength, wrapLength⟩ := scheduledUpperSend.write_lengths
    networkLaws.unlessoned transportLaws trivial inv prepared header totalLen
  cases after with
  | mk lower upper pending =>
    cases settled
    exact scheduled_upper_send_of_iface_emit prepared header totalLen inputLen
      emitLength wrapLength emitted

/-- Transfer live component histories across any segment of scheduler reach. -/
theorem layerStatesLive_of_schedule_from
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {pre s : Joined R MB TM UM B G C O U P Rows Addr}
    (before : LayerStatesLive bundle pre)
    (run : PollReach tcp udp
      (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄))) pre s) :
    LayerStatesLive bundle s := by
  have hC := chain_lawful bundle.joini.toHeldLessons bundle.insideRetry bundle.resi
    bundle.m₁.lawful bundle.m₁.answers bundle.m₂.lawful bundle.p₂.ofRel
    (Nat.le_trans (Nat.le_add_right _ _) bundle.hb) bundle.hand₁
  have haC := chain_answers bundle.joini bundle.resi bundle.m₁.lawful bundle.m₁.answers
    bundle.m₂.lawful bundle.m₂.answers bundle.hand₁
  have hP := pair_lawful (num := ipUpRouted) bundle.m₃.lawful bundle.m₄.lawful
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  have haP := pair_answers (num := ipUpRouted) bundle.m₃.lawful bundle.m₄.lawful
    bundle.m₃.answers bundle.m₄.answers ipUpRouted_total
  have hc := chain_lawful bundle.join.toHeldLessons bundle.retries
    (bundle.res.unlessoned ipLessonCall ipLessonAnswer) hC.unlessoned haC.unlessoned hP
    (pair_padsNothing bundle.p₃.ofRel bundle.p₄.ofRel) bundle.hb bundle.hand.unlessoned
  have ha := chain_answers bundle.join (bundle.res.unlessoned ipLessonCall ipLessonAnswer)
    hC.unlessoned haC.unlessoned hP haP bundle.hand.unlessoned
  obtain ⟨_, hStart⟩ := before.outerInv
  obtain ⟨H, hInv⟩ := chain_schedule_reach hC.unlessoned hP (bundle.res.unlessoned ipLessonCall ipLessonAnswer)
    hc ha run hStart
  exact layerStatesLive_of_outerChainInv ⟨H, hInv⟩

/-- Transfer live component histories across scheduler reach with IPv4 acquisition. -/
theorem layerStatesLive_of_acquire_from
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {pre s : Joined R MB TM UM B G C O U P Rows Addr}
    {event : Bool → E₂}
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (before : LayerStatesLive bundle pre)
    (run : PollReach tcp udp
      (chainAcquireApi (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄)))) pre s) :
    LayerStatesLive bundle s := by
  have hC := chain_lawful bundle.joini.toHeldLessons bundle.insideRetry bundle.resi
    bundle.m₁.lawful bundle.m₁.answers bundle.m₂.lawful bundle.p₂.ofRel
    (Nat.le_trans (Nat.le_add_right _ _) bundle.hb) bundle.hand₁
  have haC := chain_answers bundle.joini bundle.resi bundle.m₁.lawful bundle.m₁.answers
    bundle.m₂.lawful bundle.m₂.answers bundle.hand₁
  have hP := pair_lawful (num := ipUpRouted) bundle.m₃.lawful bundle.m₄.lawful
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  have haP := pair_answers (num := ipUpRouted) bundle.m₃.lawful bundle.m₄.lawful
    bundle.m₃.answers bundle.m₄.answers ipUpRouted_total
  have hc := chain_lawful bundle.join.toHeldLessons bundle.retries
    (bundle.res.unlessoned ipLessonCall ipLessonAnswer) hC.unlessoned haC.unlessoned hP
    (pair_padsNothing bundle.p₃.ofRel bundle.p₄.ofRel) bundle.hb bundle.hand.unlessoned
  have ha := chain_answers bundle.join (bundle.res.unlessoned ipLessonCall ipLessonAnswer)
    hC.unlessoned haC.unlessoned hP haP bundle.hand.unlessoned
  have acquireLayer (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB)
      (calls : List PollIpEv) (active : Bool) (live : ∃ log, Rel₂ ip log calls) :
      ∃ written, fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip
          (acquiringEnabled link.medium active) = ok written ∧
        ∃ log, Rel₂ written log (calls ++ [.above (.call (.acquiring (acquiringEnabled link.medium active)))]) := by
    obtain ⟨log, live⟩ := live
    obtain ⟨written, ran, kept⟩ := acquire link ip log calls active live
    exact ⟨written, ran, _, kept⟩
  obtain ⟨_, hStart⟩ := before.outerInv
  obtain ⟨H, hInv⟩ :=
    chain_acquire_schedule_reach hC.unlessoned hP (bundle.res.unlessoned ipLessonCall ipLessonAnswer)
      hc ha (fun _ => rfl) acquireLayer run hStart
  exact layerStatesLive_of_outerChainInv ⟨H, hInv⟩

/-- Parametric reach extraction under `chainScheduleApi`. -/
theorem layerStatesLive_of_reach_schedule
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : Joined R MB TM UM B G C O U P Rows Addr}
    (run : PollReach tcp udp
      (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄))) initial s) :
    LayerStatesLive bundle s :=
  layerStatesLive_of_schedule_from layerStatesLive_start run

/-- Transport selection frames all four component histories and the join records. -/
theorem layerStatesLive_choose_transport
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : Joined R MB TM UM B G C O U P Rows Addr}
    (live : LayerStatesLive bundle s) (turn : layer.Turn) :
    LayerStatesLive bundle (chooseTransport s turn) := by
  obtain ⟨H, h₁, h₂, lower, upper, frame⟩ := live.outerInv
  exact layerStatesLive_of_outerChainInv ⟨H, h₁, h₂, lower, upper, frame⟩

/-- Full scheduler reach keeps live component histories across addressed selections. -/
theorem layerStatesLive_of_reach_transport_choice
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : Joined R MB TM UM B G C O U P Rows Addr}
    (run : PollReach tcp udp
      (pollTransportChoiceApi (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄)))) initial s) :
    LayerStatesLive bundle s :=
  poll_transport_choice_invariant run layerStatesLive_start
    (fun reached before => layerStatesLive_of_schedule_from before reached)
    (fun _ turn live => layerStatesLive_choose_transport live turn)
    (fun clock ended live => layerStatesLive_of_outerChainInv (OuterChainInv.expire clock ended live.outerInv))

/-- Acquisition and addressed transport choices preserve the same joined histories. -/
theorem layerStatesLive_of_acquire_transport_choice_from
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {pre s : Joined R MB TM UM B G C O U P Rows Addr}
    {event : Bool → E₂}
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (before : LayerStatesLive bundle pre)
    (run : PollReach tcp udp
      (pollTransportChoiceApi (chainAcquireApi (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄))))) pre s) :
    LayerStatesLive bundle s :=
  poll_transport_choice_invariant run before
    (fun reached before => layerStatesLive_of_acquire_from acquire before reached)
    (fun _ turn live => layerStatesLive_choose_transport live turn)
    (fun clock ended live => layerStatesLive_of_outerChainInv (OuterChainInv.expire clock ended live.outerInv))

/-- Recover the ordinary layer histories from the constructor start through both call families. -/
theorem layerStatesLive_of_reach_acquire_transport_choice
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : Joined R MB TM UM B G C O U P Rows Addr}
    {event : Bool → E₂}
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (run : PollReach tcp udp
      (pollTransportChoiceApi (chainAcquireApi (chainScheduleApi (networkTakes R MB)
        (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst (chainApi (pairApi a₃ a₄))))) initial s) :
    LayerStatesLive bundle s :=
  layerStatesLive_of_acquire_transport_choice_from acquire layerStatesLive_start run

/-- Parametric reach extraction under the base `chainApi (pairApi a₃ a₄)`
(without `chainScheduleApi`), via `Reach.withScheduleCalls`. -/
theorem layerStatesLive_of_reach_base
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : Joined R MB TM UM B G C O U P Rows Addr}
    (run : PollReach tcp udp (chainApi (pairApi a₃ a₄)) initial s) :
    LayerStatesLive bundle s :=
  layerStatesLive_of_reach_schedule run.withScheduleCalls

/-- **Pre-commit idle lower prepare transfer (no `chainScheduleApi` required):**
any no-offer lower prepare advances `OuterChainInv` and `LayerStatesLive` via
`chain_lower_prepare_none`, keeping the upper transport pair untouched. -/
theorem layerStatesLive_of_lower_idle_prepare
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {pre : Joined R MB TM UM B G C O U P Rows Addr}
    {nextLower : Network R MB} {tick : U64}
    (livePre : LayerStatesLive bundle pre)
    (idle : (networkTakes R MB).LayerInst.prepare pre.lower tick = ok (none, nextLower)) :
    LayerStatesLive bundle { pre with lower := nextLower } := by
  have hC := chain_lawful bundle.joini.toHeldLessons bundle.insideRetry bundle.resi
    bundle.m₁.lawful bundle.m₁.answers bundle.m₂.lawful bundle.p₂.ofRel
    (Nat.le_trans (Nat.le_add_right _ _) bundle.hb) bundle.hand₁
  obtain ⟨H, hInv⟩ := livePre.outerInv
  obtain ⟨H', -, hInv'⟩ := chain_lower_prepare_none hC.unlessoned trivial hInv idle
  exact layerStatesLive_of_outerChainInv ⟨H', hInv'⟩

/-- The live Link/IP history at the ready point determines every UDP retry re-prepare. -/
theorem LayerStatesLive.udpRetryNetworkOfLower
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {joined : Joined R MB TM UM B G C O U P Rows Addr}
    {ready after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {pending : layer.Pending (fictionet_interface_packets.Frame U32)}
    (live : LayerStatesLive bundle joined)
    (network : joined.lower = ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩) :
    UdpRetryNetwork ready after pending := by
  have networkLaws := chain_lawful bundle.joini.toHeldLessons bundle.insideRetry bundle.resi
    bundle.m₁.lawful bundle.m₁.answers bundle.m₂.lawful bundle.p₂.ofRel
    (Nat.le_trans (Nat.le_add_right _ _) bundle.hb) bundle.hand₁
  obtain ⟨_, _, _, ⟨_, lowerInv, _⟩, _, _⟩ := live.outerInv
  rw [network] at lowerInv
  exact udp_retry_network_of_chain_inv bundle.m₁.lawful bundle.m₂.lawful networkLaws lowerInv

/-- Read UDP retry receipts from the exact lower state in a related point. -/
theorem LayerStatesLive.udpRetryNetwork
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {ready : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    (live : LayerStatesLive bundle ready.joined)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      ready.concrete.ifaceState ready.concrete.sockets ready.control ready.joined) :
    UdpRetryNetwork ready.concrete after ready.control.networkPending :=
  live.udpRetryNetworkOfLower (congrArg (fun s : Joined R MB TM UM B G C O U P Rows Addr => s.lower)
    related.2)

/-- The verified lower prepare carries the native UDP step's Link and IP inputs
through the live layer laws, including the lower re-prepare on every retry. -/
theorem udp_active_step_replay_of_layerStatesLive
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {driver : device.Device D} {now : time.Instant} {isIp : Bool} {went : iface.Went}
    {before : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {ready after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {pending : layer.Pending (fictionet_interface_packets.Frame U32)}
    (rows : Machines.Storage.RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (live : LayerStatesLive bundle before.joined)
    (start : UdpPrepareStart (tcp := tcp) before ready idleTcp pending)
    (medium : ready.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet)
    (own : isIp = true → StackDriven.Own
      (⟨ready.ifaceState.stack, ⟨ready.sockets.tcp.host, ready.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (ipPayloadFits : isIp = true → ∀ {ip log calls}, Rel₂ ip log calls →
      IpPayloadFitsMtu ip)
    (coherent : ∀ {link : StackDriven.LinkState} {log calls}, link.medium = .Ethernet → Rel₁ link log calls →
      LinkLayerArp.LinkCoherent link)
    (frameBound : fictionet_layer_link.HEADER.val + b₂ + b₄ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back},
      driver.transmit before.concrete.dev now len = ok (some buf, back) →
        len ≤ buf.len → buf.len = len)
    (active : went ≠ .Nothing)
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple)) :
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined := by
  let lower : Network R MB := ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩
  have sameBefore := congrArg (fun point : Joined R MB TM UM B G C O U P Rows Addr => point.lower) related.2
  have prepared : (networkTakes R MB).LayerInst.prepare before.joined.lower
      ready.ifaceState.stack.last_now = ok (none, lower) := by
    rw [sameBefore]
    exact start.lower
  have atReady := layerStatesLive_of_lower_idle_prepare live prepared
  have retries : UdpRetryNetwork ready after pending := atReady.udpRetryNetworkOfLower rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, linkLive, ipLive, _, udpLive, _, _⟩ := atReady.unpacked
  have readyUdp : before.joined.upper.second = ready.sockets.udp.udp :=
    (congrArg (fun point : Joined R MB TM UM B G C O U P Rows Addr => point.upper.second) related.2).trans
      start.udpSame.symm
  change Rel₄ before.joined.upper.second _ _ at udpLive
  rw [readyUdp] at udpLive
  have eth (h : isIp = false) : ready.ifaceState.stack.link.medium = .Ethernet := by
    simpa only [h, Bool.false_eq_true, ↓reduceIte] using medium
  have linkRead (_ : isIp = false) (req : fictionet_interface_packets.Frame U32) :
      ∃ answer link, fictionet_layer_link.Link.prepare_header (StackEffect.Tx.linkMem)
        ready.ifaceState.stack.link req = ok (answer, link) := by
    obtain ⟨_, _, native, _, _, _, _⟩ := bundle.m₁.header req linkLive
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      StackEffect.Tx.linkMem ready.ifaceState.stack.link req = _ at native
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at native
    obtain ⟨⟨answer, written⟩, read, _⟩ := Library.bind_ok_inv native
    exact ⟨answer, written, read⟩
  exact udp_active_step_replay bundle.m₄ bundle.m₂ udpLive ipLive rows related start retries
    medium (fun h => ⟨own h, ipPayloadFits h ipLive⟩) (fun h => coherent (eth h) linkLive)
    linkRead frameBound ipHeaderBound deviceSize active returned

end Parametric

end StackGlue.Poll
