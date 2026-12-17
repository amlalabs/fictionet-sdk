import StackProofs.Top.Glue.PollAdmittedClockFirstLower

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open UdpLayerSim UdpLayerTop UdpLayerRfc
open TcpLayerTopJoin (tcpHostApiWithSettleOn)
open StackHeadlineJoin (ipUpRouted)
open StackDriven.Prepare (networkTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst

private abbrev PollTcpAb :=
  fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
    fictionet_interface_streams.tcp.TcpError

private abbrev PollPairRf :=
  layer.PairRefusal PollIpUp
    (fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)))

private abbrev PollOuterEv (Q₃ X₃ : Type) :=
  Ev (fictionet_interface_frames.Wire (Slice U8)) (layer.Either PollTcpAb Ab)
    (layer.Either layer.NoUnit layer.NoUnit)
    (layer.Either fictionet_interface_streams.tcp.TcpError fictionet_interface_datagrams_with_ports.RecvError)
    fictionet_interface_frames.Device fictionet_interface_frames.Device
    (layer.Either Q₃ UdpLayerTop.UdpPullCall) (layer.Either X₃ UdpLayerTop.UdpPullAnswer)
    fictionet_interface_datagrams.SendRefusal

private abbrev PollNetEv (Q₁ X₁ : Type) :=
  Ev (fictionet_interface_frames.Wire (Slice U8)) PollIpUp
    (fictionet_interface_datagrams.IpSend U32 Unit) PollPairRf
    fictionet_interface_frames.Device fictionet_interface_frames.Device Q₁ X₁
    fictionet_interface_datagrams.SendRefusal

private theorem chainInv_upper_second_frame
    {Q₁ X₁ : Type}
    {I₁ : Network R MB → List (PollNetEv Q₁ X₁) → Prop}
    {I₃ : fictionet_layer_tcp.Tcp TM B G C O →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {I₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List UdpPullHistoryItem → Prop}
    {s : Layers} {u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {H : List (PollOuterEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer)}
    (inv : ChainInv (networkTakes R MB) (transportsTakes Tcp UdpMem) I₁ (PairInv ipUpRouted I₃ I₄) s H)
    (preserved : ∀ {h}, I₄ s.upper.second h → I₄ u' h) :
    ChainInv (networkTakes R MB) (transportsTakes Tcp UdpMem) I₁ (PairInv ipUpRouted I₃ I₄)
      { s with upper := { s.upper with second := u' } } H := by
  obtain ⟨hNet, hTrans, hLow, ⟨h₃, h₄, hI₃, hI₄, hMerge⟩, hLk, hBel, hCam, hDwn, hOut, hAbv, hLst, hDef⟩ := inv
  exact ⟨hNet, hTrans, hLow, ⟨h₃, h₄, hI₃, preserved hI₄, hMerge⟩,
    hLk, hBel, hCam, hDwn, hOut, hAbv, hLst, hDef⟩

variable {E₁ B₁ W₁ D₁ E₂ B₂ W₂ D₂ E₃ B₃ W₃ D₃ E₄ B₄ W₄ D₄ U₁ U₂ U₃ U₄ : Type}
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
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)} {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}

/-- A UDP state change preserving the same layer relation and history can be
transported through either admitted outer stage without creating an RFC call. -/
theorem admitted_staged_outer_udp_frame
    {bundleInitial : Layers} {deviceMtu : U32}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
    {b₄ : Nat} {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄
      al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {stack : Stack R MB} {j : Layers} {u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    (st : AdmittedStagedOuter bundle linkLaws stack j)
    (preserved : ∀ {log h}, Rel₄ j.upper.second log h → Rel₄ u' log h) :
    AdmittedStagedOuter bundle linkLaws stack { j with upper := { j.upper with second := u' } } := by
  have advance {h} (before : ∃ log, Rel₄ j.upper.second log h) : ∃ log, Rel₄ u' log h := by
    obtain ⟨log, live⟩ := before
    exact ⟨log, preserved live⟩
  rcases st with ⟨H, chain⟩ | ⟨target, le, H, chain⟩
  · exact .inl ⟨H, chainInv_upper_second_frame chain advance⟩
  · exact .inr ⟨target, le, H, chainInv_upper_second_frame chain advance⟩

#print axioms admitted_staged_outer_udp_frame

end StackGlue.Poll
