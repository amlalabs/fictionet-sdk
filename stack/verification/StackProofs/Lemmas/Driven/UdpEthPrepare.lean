import StackProofs.Lemmas.Driven.UdpEthUnit
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpAfterLinkFailure

/-! # UDP's datagram planned for Ethernet: `prepare_udp_eth`

UDP's `prepare`; with a unit, the unit's plan (`udp_eth_unit_grown`); with
none, after the link found a hop unreachable (`link_failed`), UDP's
`unblocked` and a second `prepare` (`prepare_udp_after_link_failure`).

`udp_eth_prepare_grown`: from the parts grown at the stack's time, the
prepare that returned keeps them grown; nothing crosses; `PlanKept`. -/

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

/-- **`prepare_udp_eth` keeps the parts grown.** -/
theorem udp_eth_prepare_grown
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (pc : PullClears umem Rel₄) (ko : IpKeepsOwn R MB) (lk : LinkKeepsOwn) (l2 : BridgeL2)
    (sk : SendToKeeps Rel₁)
    {st : Stack R MB} {tcp : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {u : fictionet_layer_udp.Udp UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hg : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip tcp u H)
    {step : tx.UdpEthStep} {st' : Stack R MB} {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hc : tx.Stack.prepare_udp_eth umem st u = ok (step, st', udp')) :
    ∃ H', Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st'.link st'.ip tcp udp' H' ∧
      Quietly H H' ∧ PlanKept st st' := by
  have hg₀ := hg
  obtain ⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩ := hg
  obtain ⟨o, u₁, es, hpr, i₄₁, at', -, clNone⟩ := m₄.prepare st.last_now i₄
  have hpr' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      umem u st.last_now = ok (o, u₁) := hpr
  rw [StackEffect.Tx.prepare_udp_eth_eq, hpr', bind_ok] at hc
  simp only [Aeneas.Std.uncurry] at hc
  have same : ∀ st₂ : Stack R MB, st₂.link = st.link → st₂.ip = st.ip → st₂.last_now = st.last_now →
      st₂.link_due = st.link_due → PlanKept st st₂ := by
    intro st₂ el ei en ed
    refine ⟨en, by rw [el]; exact LinkOwnKept.refl _ _, by rw [ei]; exact IpOwnKept.refl _ _, ?_⟩
    rw [ed, el]
    exact id
  cases o with
  | some hd => exact udp_eth_unit_grown m₁ m₂ m₄ pc ko lk l2 sk hg₀ hpr hc
  | none =>
    have t₄' := stamped_grow t₄ at' (onTime_of_next (clNone rfl).1)
    have g₁ : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip tcp u₁ H :=
      ⟨l₁, l₂, l₃, l₄ ++ es, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄₁, j, t₁, t₂, t₃, t₄'⟩
    rw [StackEffect.Tx.prepare_udp_after_link_failure_eq] at hc
    by_cases hf : st.link_failed = true
    swap
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hc
      have := Result.ok_injective hc
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl, rfl⟩ := this
      exact ⟨H, g₁, ⟨rfl, rfl⟩, same st rfl rfl rfl rfl⟩
    simp only [hf, ↓reduceIte] at hc
    by_cases hmax : u₁.deferred_at = core.num.U64.MAX
    · simp only [hmax, ↓reduceIte] at hc
      have := Result.ok_injective hc
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl, rfl⟩ := this
      exact ⟨H, g₁, ⟨rfl, rfl⟩, same _ rfl rfl rfl rfl⟩
    simp only [hmax, ↓reduceIte] at hc
    obtain ⟨u₂, hub, i₄₂⟩ := m₄.unblocked i₄₁
    have hub' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        umem u₁ = ok u₂ := hub
    rw [hub', bind_ok] at hc
    have g₂ : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip tcp u₂ H :=
      ⟨l₁, l₂, l₃, l₄ ++ es, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄₂, j, t₁, t₂, t₃, t₄'⟩
    obtain ⟨o', u₃, es'', hpr₂, i₄₃, at'', -, clNone'⟩ := m₄.prepare st.last_now i₄₂
    have hpr₂' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        umem u₂ st.last_now = ok (o', u₃) := hpr₂
    rw [hpr₂', bind_ok] at hc
    simp only [Aeneas.Std.uncurry] at hc
    cases o' with
    | none =>
      have := Result.ok_injective hc
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl, rfl⟩ := this
      exact ⟨H, ⟨l₁, l₂, l₃, l₄ ++ es ++ es'', h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄₃, j, t₁, t₂, t₃,
        stamped_grow t₄' at'' (onTime_of_next (clNone' rfl).1)⟩, ⟨rfl, rfl⟩, same _ rfl rfl rfl rfl⟩
    | some hd =>
      obtain ⟨H', g', q, kept⟩ := udp_eth_unit_grown (st := { st with link_failed := false })
        m₁ m₂ m₄ pc ko lk l2 sk g₂ hpr₂ hc
      exact ⟨H', g', q, kept⟩

end StackDriven
