import StackProofs.Lemmas.Driven.DeliverFrame
import StackProofs.Lemmas.Driven.OwnAfter

/-! # Step `deliver`: a received frame, `Stack::deliver_frame`

`net` hands a received frame to `Stack::deliver_frame` at the stack's time
(`StackDriven.Call.deliver`): the link takes it (a complete short Ethernet
frame padded to 60 octets first), IP and the transports take what goes up,
the link's notices are drained to IP and the link's deadline synced.

`deliver_returns`: from a related state a delivery returns, on any frame.
`deliver_keeps`: from a related state, a delivery that returned keeps the
relation, each part's log grown by events at its clock at the stack's time,
the frame shown came to the link from below and nothing went down
(`Crossed (.took eth frame)`). Hypotheses: the four layers meet their specs
(`MeetsRfc`); the bridge facts of `Lemmas/Driven/Hyps.lean`
(`PathTooBigCall`, `NeverHeld`, `NeverRefused`, `TakeTooBigKeeps`, `TcpAt`,
`IpKeepsOwn`, `LinkKeepsOwn`), `ReleaseNoneCommutes`
(`Lemmas/Driven/IpPacket.lean`) and `DrainLinkUpKeeps` (D-S1's
`drain_link_up` step, `Lemmas/Driven/FrameBody.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
  {E₁ E₂ E₃ E₄ Q₂ A₂ Q₃ X₃ : Type}
  {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}
  {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
  {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD}
  {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Frame Refusal)
      (Told ToIp fictionet_interface_packets.LinkAnswer Refusal)
      (Asked LinkReq fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
      (Item Device Device)}
  {rd₂ : Reading B₂ U₂ W₂ D₂ (Took ToIp Refusal) (Told IpUp A₂ Refusal)
      (Asked IpReq (fictionet_core.layer.PairRefusal IpUp Unreachable) Q₂)
      (Item LinkReq fictionet_interface_packets.Taken)}
  {rd₃ : Reading B₃ U₃ W₃ D₃ (Took IpUp Refusal) (Told TcpUp X₃ Refusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError Q₃)
      (Item IpReq Unreachable)}
  {rd₄ : Reading B₄ U₄ W₄ D₄ (Took IpUp Refusal)
      (Told UdpUp (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) Refusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError
        (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8))
      (Item IpReq Unreachable)}
  {ipApi : Api (IpState R MB) Q₂ A₂} {tcpTakes : TcpTakes M Bf Rn Rw Ow}
  {tcpApi : Api (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) Q₃ X₃}
  {b₁ b₂ b₃ b₄ : Nat} {back : Device → Frame → Prop}
  {bk₁ : fictionet_interface_packets.Taken → ToIp → Prop}
  {bk₂ : Unreachable → IpUp → Prop}
  {u₃ : fictionet_interface_streams.tcp.TcpError → TcpUp → Prop}
  {u₄ : fictionet_interface_datagrams_with_ports.RecvError → UdpUp → Prop}
  {sz₀ : Device → Nat → Prop} {sz₁ : LinkReq → Nat → Prop} {sz₂ : IpReq → Nat → Prop}
  {sz₃ sz₄ : fictionet_core.layer.NoUnit → Nat → Prop}
  {Rel₁ : LinkState → List E₁ →
    List (LinkEv fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer) → Prop}
  {Rel₂ : IpState R MB → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
    List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop}

/-- **`deliver` keeps the relation.** -/
theorem deliver_keeps
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ptb : PathTooBigCall ipApi)
    (m₃ : Machines.Calls.MeetsRfc tcpTakes tcpApi r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (nh₃ : NeverHeld tcpTakes Rel₃) (nh₄ : NeverHeld (udpTakes umem) Rel₄)
    (nr₁ : NeverRefused linkTakes Rel₁)
    (tb₂ : TakeTooBigKeeps tmem Rel₃) (com : ReleaseNoneCommutes R MB) (ko : IpKeepsOwn R MB)
    (lk : LinkKeepsOwn) (drain : DrainLinkUpKeeps r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) (at₃ : TcpAt tcpTakes tmem s.up.device_ip_mtu)
    {frame : Slice U8} {st' : Stack R MB} {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    (hc : Stack.deliver_frame (transportsUpper tmem umem) s.stack s.up frame = ok (st', up')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now ⟨st', up'⟩ H' ∧
      Crossed (.took (isEthernet s.stack.link.medium) frame) H H' := by
  obtain ⟨hg, o⟩ := Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  obtain ⟨H', hg', del, hn, hmtu, lk', ko', due⟩ :=
    deliver_frame_grown m₁ m₂ ptb m₃ m₄ nh₃ nh₄ nr₁ tb₂ com ko lk drain at₃ hg hc
  exact ⟨H', Grown.finish (s := ⟨st', up'⟩) hg'
    (own_after (s' := ⟨st', up'⟩) o hn hmtu lk' ko' due), del⟩

/-- **`deliver` returns** from a related state, on any frame. -/
theorem deliver_returns
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ptb : PathTooBigCall ipApi)
    (m₃ : Machines.Calls.MeetsRfc tcpTakes tcpApi r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (nh₃ : NeverHeld tcpTakes Rel₃) (nh₄ : NeverHeld (udpTakes umem) Rel₄)
    (nr₁ : NeverRefused linkTakes Rel₁)
    (tb₂ : TakeTooBigKeeps tmem Rel₃) (com : ReleaseNoneCommutes R MB) (ko : IpKeepsOwn R MB)
    (lk : LinkKeepsOwn) (drain : DrainLinkUpKeeps r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) (at₃ : TcpAt tcpTakes tmem s.up.device_ip_mtu)
    (frame : Slice U8) :
    ∃ r, Stack.deliver_frame (transportsUpper tmem umem) s.stack s.up frame = ok r := by
  obtain ⟨hg, -⟩ := Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  exact deliver_frame_returns m₁ m₂ ptb m₃ m₄ nh₃ nh₄ nr₁ tb₂ com ko lk drain at₃ hg frame

end StackDriven
