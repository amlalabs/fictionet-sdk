import StackProofs.Lemmas.Driven.UdpTx
import StackProofs.Effect.Tx.PrepareUdpIp
import LinkLayer.Effect.Header

/-! # UDP's datagram planned for a bare IP link: `prepare_udp_ip`

`udp_ip_prepare_grown`: from the parts grown at the stack's time,
`prepare_udp_ip` that returned keeps them grown; nothing crosses the outer
sides; the stack is as it was but for IP, whose `Own` parts are kept. By
cases:
* UDP owes nothing;
* IP's header is `Now` and the link carries the family: the plan (nothing
  crosses yet);
* IP answers `Later`: IP's `want`, UDP's `deferred`;
* IP refuses (`Never`), or IP's header is `Now` to a family the link does
  not carry (the link refuses, `Never(LocalNetwork)`): UDP's `unsent`, then
  `drain_udp_pulls` hands the error up. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

/-- The link refuses, for good, a frame to a next hop of a family it does
not carry. -/
theorem link_header_unsupported {s : LinkState} {dest : fictionet_core.addresses.Address}
    (hs : fictionet_layer_link.Link.supports_family
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s dest = ok false)
    {rq : LinkReq} (fam : SameFamily rq.next_hop dest) :
    linkTakes.LayerInst.header s rq = ok (.Never .LocalNetwork) := by
  rw [LinkEffect.supports_family_eq] at hs
  have hs := Result.ok_injective hs
  have dis : LinkEffect.v6DisabledHop s rq.next_hop := by
    cases hd : dest with
    | V4 a => rw [hd] at hs; simp at hs
    | V6 a =>
      rw [hd] at hs fam
      cases hn : rq.next_hop with
      | V4 b => rw [hn] at fam; exact absurd fam id
      | V6 b => exact ⟨⟨b, rfl⟩, by simpa using hs⟩
  exact (LinkEffect.header_effect _ s rq _).mpr (.disabledV6 dis)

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

/-- **`prepare_udp_ip` keeps the parts grown.** -/
theorem udp_ip_prepare_grown
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc ipTakes ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (hf : IpHeaderFacts Rel₂) (pc : PullClears umem Rel₄) (ko : IpKeepsOwn)
    {st : Stack} {up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hg : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip up.tcp up.udp H)
    {step : tx.UdpIpStep} {st' : Stack} {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hc : tx.Stack.prepare_udp_ip umem st up.udp = ok (step, st', udp')) :
    ∃ H', Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st'.link st'.ip up.tcp udp' H' ∧
      Quietly H H' ∧ st' = { st with ip := st'.ip } ∧ IpOwnKept st.ip st'.ip st.last_now := by
  obtain ⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩ := hg
  obtain ⟨o, u₁, es, hpr, i₄₁, at', clSome, clNone⟩ := m₄.prepare st.last_now i₄
  have hpr' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      umem up.udp st.last_now = ok (o, u₁) := hpr
  rw [StackEffect.Tx.prepare_udp_ip_eq, hpr', bind_ok] at hc
  cases o with
  | none =>
    simp only [Aeneas.Std.uncurry] at hc
    obtain ⟨rfl, rfl, rfl⟩ : step = .None ∧ st' = st ∧ udp' = u₁ := by
      have := Result.ok_injective hc
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
    exact ⟨H, ⟨l₁, l₂, l₃, l₄ ++ es, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄₁, j, t₁, t₂, t₃,
      stamped_grow t₄ at' (onTime_of_next (clNone rfl).1)⟩, ⟨rfl, rfl⟩, rfl, IpOwnKept.refl _ _⟩
  | some hd =>
    obtain ⟨-, -, on, -, unsentC, deferC⟩ := clSome hd rfl
    have t₄' := stamped_grow t₄ at' on
    simp only [Aeneas.Std.uncurry] at hc
    obtain ⟨r, hr, hc⟩ := bind_ok_inv hc
    obtain ⟨a, ha, cases⟩ := tx_ip_header_cases hr
    obtain ⟨o₂, ho₂, nowC, -, neverC⟩ := m₂.header hd.requested i₂
    rw [ha] at ho₂
    obtain rfl := (Result.ok_injective ho₂).symm
    -- the refusal of UDP's unit for good, IP's and the link's logs given
    have refused : ∀ (why : Refusal) (ip₂ : IpState) (l₂' : List E₂) (e₂ : List (IpEv Q₂ A₂))
        (link₂ : LinkState) (l₁' : List E₁) (e₁ : List (LinkEv _ _)),
        Rel₂ ip₂ l₂' (h₂ ++ e₂) → Stamped r₂ (middles g) st.last_now l₂' → ip₂ = st.ip →
        Rel₁ link₂ l₁' (h₁ ++ e₁) → Stamped r₁ (bottoms g) st.last_now l₁' → link₂ = st.link →
        (∀ {hp : List (PairLog Q₃ X₃ _ _)} {H}, DJoins h₁ h₂ hp h₃ h₄ H →
          ∃ ep, DJoins (h₁ ++ e₁) (h₂ ++ e₂) (hp ++ ep) h₃
            (h₄ ++ [.down (.request hd.requested), .unsent why]) H) →
        (do
            let udp2 ←
              fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
                umem u₁ st.last_now why
            let udp3 ← tx.drain_udp_pulls umem udp2 st.last_now
            ok (tx.UdpIpStep.Retry, st, udp3)) = ok (step, st', udp') →
        ∃ H', Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st'.link st'.ip up.tcp udp' H' ∧
          Quietly H H' ∧ st' = { st with ip := st'.ip } ∧ IpOwnKept st.ip st'.ip st.last_now := by
      intro why ip₂ l₂' e₂ link₂ l₁' e₁ i₂' t₂' eip i₁' t₁' elink jr hrun
      subst eip elink
      obtain ⟨u₂, es', hu, i₄₂, at'', on''⟩ := unsentC why
      have hu' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
          umem u₁ st.last_now why = ok u₂ := hu
      obtain ⟨u₃, l₄', e₄, hd₃, i₄₃, t₄'', jd⟩ :=
        udp_drain_keeps (Q₂ := Q₂) (A₂ := A₂) (Q₃ := Q₃) (X₃ := X₃) m₄ pc i₄₂
          (stamped_grow t₄' at'' on'')
      rw [hu', bind_ok, hd₃, bind_ok] at hrun
      have := Result.ok_injective hrun
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl, rfl⟩ := this
      obtain ⟨ep, j'⟩ := jr j
      obtain ⟨ep', E, j'', c, d⟩ := jd j'
      exact ⟨H ++ E, ⟨l₁', l₂', l₃, l₄', _, _, _, h₃, _, i₁', i₂', i₃, by simpa using i₄₃, j'', t₁', t₂',
        t₃, t₄''⟩, ⟨by simp [c], by simp [d]⟩, rfl, IpOwnKept.refl _ _⟩
    rcases cases with ⟨carried, rfl⟩ | ⟨uncarried, ⟨⟨ipHd, rfl⟩, rfl⟩ | ⟨notNow, rfl⟩⟩
    · cases r with
      | Now ipHd =>
        obtain ⟨len, hlen, hc⟩ := bind_ok_inv hc
        have := Result.ok_injective hc
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl, rfl⟩ := this
        exact ⟨H, ⟨l₁, l₂, l₃, l₄ ++ es, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄₁, j, t₁, t₂, t₃, t₄'⟩,
          ⟨rfl, rfl⟩, rfl, IpOwnKept.refl _ _⟩
      | Later =>
        obtain ⟨ip', es₂, hw, i₂', at₂, on₂⟩ := m₂.want st.last_now hd.requested i₂
        obtain ⟨u₂, es', hdf, i₄₂, at'', on''⟩ := deferC
        have hw' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
            IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
            st.ip st.last_now hd.requested = ok ip' := hw
        have hdf' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
            umem u₁ st.last_now = ok u₂ := hdf
        rw [hw', bind_ok, hdf', bind_ok] at hc
        have := Result.ok_injective hc
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl, rfl⟩ := this
        exact ⟨H, ⟨l₁, l₂ ++ es₂, l₃, l₄ ++ es ++ es', h₁, h₂, _, h₃, _, i₁, i₂', i₃, i₄₂.1,
          joins_second_deferred j _, t₁,
          stamped_grow t₂ at₂ on₂, t₃, stamped_grow t₄' at'' on''⟩, ⟨rfl, rfl⟩, rfl,
          ko.want _ _ _ _ hw⟩
      | Never why =>
        obtain ⟨es₂, i₂', at₂, on₂⟩ := neverC why rfl st.last_now
        exact refused why st.ip (l₂ ++ es₂) _ st.link l₁ [] i₂' (stamped_grow t₂ at₂ on₂) rfl
          (by simpa using i₁) t₁ rfl (fun j => by
            obtain ⟨ep, j'⟩ := joins_ip_never j hd.requested why
            exact ⟨ep, by simpa using j'⟩) hc
    · -- IP said `Now` to a family the link does not carry: the link refuses
      obtain ⟨-, -, -, reqC⟩ := nowC ipHd rfl
      obtain ⟨es₂, i₂', at₂, on₂⟩ := reqC st.last_now .LocalNetwork
      obtain ⟨fam, -, -⟩ := hf _ _ _ _ _ i₂ ha
      have lh := link_header_unsupported uncarried fam
      obtain ⟨o₁, ho₁, -, -, neverL⟩ := m₁.header ipHd.requested i₁
      rw [lh] at ho₁
      obtain rfl := (Result.ok_injective ho₁).symm
      obtain ⟨es₁, i₁', at₁, on₁⟩ := neverL .LocalNetwork rfl st.last_now
      exact refused .LocalNetwork st.ip (l₂ ++ es₂) _ st.link (l₁ ++ es₁) _ i₂'
        (stamped_grow t₂ at₂ on₂) rfl i₁' (stamped_grow t₁ at₁ on₁) rfl
        (fun j => joins_link_never j hd.requested ipHd.requested .LocalNetwork) hc
    · cases r with
      | Now hd' => exact absurd rfl (notNow hd')
      | Later =>
        obtain ⟨ip', es₂, hw, i₂', at₂, on₂⟩ := m₂.want st.last_now hd.requested i₂
        obtain ⟨u₂, es', hdf, i₄₂, at'', on''⟩ := deferC
        have hw' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
            IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
            st.ip st.last_now hd.requested = ok ip' := hw
        have hdf' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
            umem u₁ st.last_now = ok u₂ := hdf
        rw [hw', bind_ok, hdf', bind_ok] at hc
        have := Result.ok_injective hc
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl, rfl⟩ := this
        exact ⟨H, ⟨l₁, l₂ ++ es₂, l₃, l₄ ++ es ++ es', h₁, h₂, _, h₃, _, i₁, i₂', i₃, i₄₂.1,
          joins_second_deferred j _, t₁,
          stamped_grow t₂ at₂ on₂, t₃, stamped_grow t₄' at'' on''⟩, ⟨rfl, rfl⟩, rfl,
          ko.want _ _ _ _ hw⟩
      | Never why =>
        obtain ⟨es₂, i₂', at₂, on₂⟩ := neverC why rfl st.last_now
        exact refused why st.ip (l₂ ++ es₂) _ st.link l₁ [] i₂' (stamped_grow t₂ at₂ on₂) rfl
          (by simpa using i₁) t₁ rfl (fun j => by
            obtain ⟨ep, j'⟩ := joins_ip_never j hd.requested why
            exact ⟨ep, by simpa using j'⟩) hc

end StackDriven
