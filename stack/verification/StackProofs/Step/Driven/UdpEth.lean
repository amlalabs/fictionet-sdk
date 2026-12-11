import StackProofs.Lemmas.Driven.UdpEthPrepare
import StackProofs.Lemmas.Driven.OwnAfter
import StackProofs.Lemmas.EffectSupport

/-! # Step `udpEth`: UDP's datagram planned for Ethernet

`net`'s `drain_udp_tx_body` asks `Stack::prepare_udp_eth` for UDP's next
datagram (`StackDriven.Call.udpEth`) and may stop there. IP's header is
asked first, then the link's decision (`send_to`, bridge L2).

* `udp_eth_returns`: from a related state the prepare returns (the plan's
  lengths fit a `usize`: `14 + b₂ + b₄` does).
* `udp_eth_keeps`: it keeps the relation, nothing crossing the outer sides.
  Hypotheses: the layers' `MeetsRfc`, `PullClears` (bridge U1),
  `IpKeepsOwn`, `LinkKeepsOwn`, `BridgeL2`, `SendToKeeps`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

local notation "LKM" =>
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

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
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
    List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop}

/-- **`udpEth` keeps the relation.** -/
theorem udp_eth_keeps
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (pc : PullClears umem Rel₄) (ko : IpKeepsOwn R MB) (lk : LinkKeepsOwn) (l2 : BridgeL2)
    (sk : SendToKeeps Rel₁)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    {step : tx.UdpEthStep} {st' : (Stack R MB)} {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hc : tx.Stack.prepare_udp_eth umem s.stack s.up.udp = ok (step, st', udp')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
        ⟨st', { s.up with udp := udp' }⟩ H' ∧ Crossed .quiet H H' := by
  obtain ⟨hg, o⟩ := Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  obtain ⟨H', hg', q, hn, lk', ko', due⟩ := udp_eth_prepare_grown m₁ m₂ m₄ pc ko lk l2 sk hg hc
  exact ⟨H', Grown.finish (s := ⟨st', { s.up with udp := udp' }⟩) hg'
    (own_after (s' := ⟨st', { s.up with udp := udp' }⟩) o hn rfl lk' ko' (due o.link_due)), q⟩

/-- `prepare_udp_eth_unit` returns from UDP, IP and the link related. -/
theorem udp_eth_unit_returns
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (pc : PullClears umem Rel₄) (l2 : BridgeL2) (hb : 14 + b₂ + b₄ ≤ Usize.max)
    {st : (Stack R MB)} {u : fictionet_layer_udp.Udp UX UM UP UR UAD} {l₁ : List E₁} {l₂ : List E₂}
    {l₄ g₄ : List E₄} {h₁ : List (LinkEv _ _)} {h₂ : List (IpEv Q₂ A₂)} {h₄ : List (UdpEv _ _)}
    (i₁ : Rel₁ st.link l₁ h₁) (i₂ : Rel₂ st.ip l₂ h₂) (i₄ : Rel₄ u l₄ h₄)
    (t₄ : Stamped r₄ g₄ st.last_now l₄)
    {hd : fictionet_core.layer.Header IpReq} {u₁ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hpr : (udpTakes umem).LayerInst.prepare u st.last_now = ok (some hd, u₁)) :
    ∃ r, tx.Stack.prepare_udp_eth_unit umem st u₁ st.last_now hd = ok r := by
  obtain ⟨o, u₁', es, hpr', -, at', clSome, -⟩ := m₄.prepare st.last_now i₄
  rw [hpr] at hpr'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpr')
  obtain ⟨hlen, -, on, -, unsentC, deferC⟩ := clSome hd rfl
  obtain ⟨a, ha, nowC, -, -⟩ := m₂.header hd.requested i₂
  have ha' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      st.ip hd.requested = ok a := ha
  rw [StackEffect.Tx.prepare_udp_eth_unit_eq, ha', bind_ok]
  have drain : ∀ why, ∃ u₃, (do
      let udp1 ← fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
        umem u₁ st.last_now why
      tx.drain_udp_pulls umem udp1 st.last_now) = ok u₃ := by
    intro why
    obtain ⟨u₂, es', hu, i₄₂, at'', on''⟩ := unsentC why
    have hu' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
        umem u₁ st.last_now why = ok u₂ := hu
    obtain ⟨u₃, -, -, hd₃, -⟩ := udp_drain_keeps (Q₂ := Q₂) (A₂ := A₂) (Q₃ := Unit) (X₃ := Unit) m₄ pc
      i₄₂ (stamped_grow (stamped_grow t₄ at' on) at'' on'')
    exact ⟨u₃, by rw [hu', bind_ok, hd₃]⟩
  cases a with
  | Later =>
    obtain ⟨ip', -, hw, -⟩ := m₂.want st.last_now hd.requested i₂
    obtain ⟨u₂, -, hdf, -⟩ := deferC
    have hw' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        st.ip st.last_now hd.requested = ok ip' := hw
    have hdf' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
        umem u₁ st.last_now = ok u₂ := hdf
    simp only [hw', bind_ok, hdf']
    exact ⟨_, rfl⟩
  | Never why =>
    obtain ⟨u₃, hu₃⟩ := drain why
    simp only
    obtain ⟨u₂, hu₂, hd₂⟩ := bind_ok_inv hu₃
    rw [hu₂, bind_ok, hd₂, bind_ok]
    exact ⟨_, rfl⟩
  | Now ipHd =>
    obtain ⟨hl₂, -⟩ := nowC ipHd rfl
    obtain ⟨⟨sto, l⟩, hs⟩ := l2.returns st.link ipHd.requested
    simp only
    rw [hs, bind_ok]
    simp only [Aeneas.Std.uncurry]
    cases sto with
    | Now mac =>
      obtain ⟨n1, hn1, hv1⟩ := StackDifftest.ok_of_spec (Usize.add_spec (x := fictionet_layer_link.HEADER)
        (y := ipHd.len) (by unfold fictionet_layer_link.HEADER; scalar_tac))
      simp only [hn1, bind_ok]
      obtain ⟨n2, hn2, -⟩ := StackDifftest.ok_of_spec (Usize.add_spec (x := n1) (y := hd.len) (by
        unfold fictionet_layer_link.HEADER at hv1
        scalar_tac))
      simp only [hn2, bind_ok]
      split <;> exact ⟨_, rfl⟩
    | Later =>
      obtain ⟨-, rfl⟩ := l2.later _ _ _ hs
      obtain ⟨link', -, hw, -⟩ := m₁.want st.last_now ipHd.requested i₁
      have hw' : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
          LKM st.link st.last_now ipHd.requested = ok link' := hw
      obtain ⟨u₂, -, hdf, -⟩ := deferC
      have hdf' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
          umem u₁ st.last_now = ok u₂ := hdf
      obtain ⟨st₂, hsy, -⟩ := sync_keeps { st with link := link' }
      rw [StackEffect.Tx.prepare_udp_unresolved_eth_eq]
      simp only [hw', bind_ok, hsy, hdf']
      split <;> exact ⟨_, rfl⟩
    | Never why =>
      obtain ⟨u₃, hu₃⟩ := drain why
      obtain ⟨u₂, hu₂, hd₂⟩ := bind_ok_inv hu₃
      simp only [hu₂, bind_ok, hd₂]
      exact ⟨_, rfl⟩

/-- **`udpEth` returns** from a related state. -/
theorem udp_eth_returns
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (pc : PullClears umem Rel₄) (l2 : BridgeL2) (hb : 14 + b₂ + b₄ ≤ Usize.max)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) :
    ∃ r, tx.Stack.prepare_udp_eth umem s.stack s.up.udp = ok r := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, -⟩ := hr
  have t₄ := Stamped.refl (r := r₄) (seconds g) s.stack.last_now
  obtain ⟨o, u₁, es, hpr, i₄₁, at', -, clNone⟩ := m₄.prepare s.stack.last_now i₄
  have hpr' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      umem s.up.udp s.stack.last_now = ok (o, u₁) := hpr
  rw [StackEffect.Tx.prepare_udp_eth_eq, hpr', bind_ok]
  simp only [Aeneas.Std.uncurry]
  cases o with
  | some hd => exact udp_eth_unit_returns m₁ m₂ m₄ pc l2 hb i₁ i₂ i₄ t₄ hpr
  | none =>
    simp only
    rw [StackEffect.Tx.prepare_udp_after_link_failure_eq]
    by_cases hf : s.stack.link_failed = true
    swap
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
    simp only [hf, ↓reduceIte]
    by_cases hmax : u₁.deferred_at = core.num.U64.MAX
    · simp only [hmax, ↓reduceIte]
      exact ⟨_, rfl⟩
    simp only [hmax, ↓reduceIte]
    obtain ⟨u₂, hub, i₄₂⟩ := m₄.unblocked i₄₁
    have hub' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        umem u₁ = ok u₂ := hub
    rw [hub', bind_ok]
    obtain ⟨o', u₃, -, hpr₂, -⟩ := m₄.prepare s.stack.last_now i₄₂
    have hpr₂' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        umem u₂ s.stack.last_now = ok (o', u₃) := hpr₂
    rw [hpr₂', bind_ok]
    simp only [Aeneas.Std.uncurry]
    cases o' with
    | none => exact ⟨_, rfl⟩
    | some hd =>
      exact udp_eth_unit_returns (st := { s.stack with link_failed := false }) m₁ m₂ m₄ pc l2 hb i₁
        i₂ i₄₂ (stamped_grow t₄ at' (onTime_of_next (clNone rfl).1)) hpr₂

end StackDriven
