import StackProofs.Lemmas.Driven.UdpIpPrepare
import StackProofs.Lemmas.Driven.OwnAfter
import StackProofs.Lemmas.Driven.SliceWrite
import StackProofs.Effect.Tx.EmitUdpIp
import LinkLayer.Step.Driven.BareIp

/-! # Step `udpIpEmit`: UDP's datagram written on a bare IP link

`net` prepares UDP's next datagram (`prepare_udp_ip`) and, given a buffer of
the plan's length, writes it (`emit_udp_ip`): UDP's octets into
`out[hdr..total]`, IP's header over `out[..total]`
(`StackDriven.Call.udpIpEmit`). The bare link writes nothing in front
(bridge L5, `header_bare`, `wrap_bare`), so the link's log takes the IP
packet and hands it down as the frame.

`udp_ip_emit_keeps`: on a bare IP link (`net` calls it only there), the
prepare and the emit keep the relation, and exactly the octets written go
down (`Crossed (.wrote out')`). Hypotheses as `udp_ip_keeps`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

/-- Two addresses of one family are both carried by the link, or neither. -/
theorem supports_same_family {s : LinkState} {a b : fictionet_core.addresses.Address}
    (fam : SameFamily a b) :
    fictionet_layer_link.Link.supports_family
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s a =
      fictionet_layer_link.Link.supports_family
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s b := by
  rw [LinkEffect.supports_family_eq, LinkEffect.supports_family_eq]
  cases a <;> cases b <;> simp_all [SameFamily]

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
  {ipApi : Api IpState Q₂ A₂} {tcpTakes : TcpTakes M Bf Rn Rw Ow}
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
  {Rel₂ : IpState → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
    List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop}

/-- **`udpIpEmit` keeps the relation**, on a bare IP link. -/
theorem udp_ip_emit_keeps
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc ipTakes ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (hf : IpHeaderFacts Rel₂) (ko : IpKeepsOwn)
    {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) (hmed : s.stack.link.medium = .Ip)
    {st₁ st' : Stack} {udp₁ udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} {plan : tx.IpPlan}
    {out out' : Slice U8}
    (hp : tx.Stack.prepare_udp_ip umem s.stack s.up.udp = ok (.Emit plan, st₁, udp₁))
    (hlen : out.length = plan.total.val)
    (he : tx.Stack.emit_udp_ip umem st₁ udp₁ plan out = ok (st', udp', out')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
        ⟨st', { s.up with udp := udp' }⟩ H' ∧ Crossed (.wrote out') H H' := by
  obtain ⟨⟨l₁, l₂, l₃, l₄, h₁, h₂, hpl, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩, o⟩ :=
    Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  set T := s.stack.last_now
  obtain ⟨ou, u₁, es, hpr, i₄₁, at', clSome, -⟩ := m₄.prepare T i₄
  have hpr' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      umem s.up.udp T = ok (ou, u₁) := hpr
  rw [StackEffect.Tx.prepare_udp_ip_eq, hpr', bind_ok] at hp
  cases ou with
  | none =>
    have := Prod.mk.inj (Result.ok_injective hp)
    cases this.1
  | some hd =>
  obtain ⟨-, szd, on, emitC, -, -⟩ := clSome hd rfl
  simp only [Aeneas.Std.uncurry] at hp
  obtain ⟨r, hr', hp⟩ := bind_ok_inv hp
  obtain ⟨a, ha, cases⟩ := tx_ip_header_cases hr'
  obtain ⟨o₂, ho₂, nowC, -, -⟩ := m₂.header hd.requested i₂
  rw [ha] at ho₂
  have eo : a = o₂ := Result.ok_injective ho₂
  subst eo
  -- only IP's `Now` to a family the link carries plans an emit
  obtain ⟨ipHd, rfl, carried⟩ : ∃ ipHd, a = .Now ipHd ∧
      fictionet_layer_link.Link.supports_family
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.stack.link hd.requested.destination = ok true := by
    cases r with
    | Now ipHd =>
      rcases cases with ⟨c, rfl⟩ | ⟨-, ⟨-, e⟩ | ⟨n, rfl⟩⟩
      · exact ⟨ipHd, rfl, c⟩
      · cases e
      · exact absurd rfl (n ipHd)
    | Later =>
      obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      cases (Prod.mk.inj (Result.ok_injective hp)).1
    | Never why =>
      obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      cases (Prod.mk.inj (Result.ok_injective hp)).1
  rcases cases with ⟨-, rfl⟩ | ⟨c, -⟩
  swap
  · rw [carried] at c
    cases Result.ok_injective c
  obtain ⟨wlen, -, wrapC, -⟩ := nowC ipHd rfl
  obtain ⟨fam, bytesLe, leastLe⟩ := hf _ _ _ _ _ i₂ ha
  obtain ⟨i, hi, hp⟩ := bind_ok_inv hp
  have hiv : i.val = ipHd.len.val + hd.len.val := by
    obtain ⟨i', hi', hv⟩ := StackDifftest.ok_of_spec (Usize.add_spec (x := ipHd.len) (y := hd.len)
      (by
        have := (Usize.add_spec (x := ipHd.len) (y := hd.len))
        rw [hi] at hi'
        scalar_tac))
    rw [hi] at hi'
    cases Result.ok_injective hi'
    exact hv
  sorry

end StackDriven
