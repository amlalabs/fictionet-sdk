import StackProofs.Lemmas.Driven.UdpEthPrepare
import StackProofs.Lemmas.Driven.SliceWrite

/-! # UDP's datagram planned for Ethernet: what an emit stands on

`udp_eth_prepare_emit`: when `prepare_udp_eth` plans an emit, UDP prepared
`hd` (from the state the emit runs on, its `emit` clause given), IP's header
of it is `Now ipHd` (IP unchanged), the link's decision `send_to` is
`Now mac` (the link after it is the plan's), and the plan's lengths are
`14 + ipHd.len`, `+ hd.len` and at least `MIN_FRAME`; the parts are grown at
the stack's time with the link as before `send_to`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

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

/-- **What a planned Ethernet emit stands on**, from the unit. -/
theorem udp_eth_unit_emit
    (m₂ : Machines.Calls.MeetsRfc ipTakes ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    {st : Stack} {tcp : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {u : fictionet_layer_udp.Udp UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hg : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip tcp u H)
    {hd₀ : fictionet_core.layer.Header IpReq} {u₁' : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hpr : (udpTakes umem).LayerInst.prepare u st.last_now = ok (some hd₀, u₁'))
    {plan : tx.EthPlan} {st₁ : Stack} {u₁ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hc : tx.Stack.prepare_udp_eth_unit umem st u₁' st.last_now hd₀ = ok (.Emit plan, st₁, u₁)) :
    ∃ (l₁ : List E₁) (l₂ : List E₂) (l₃ : List E₃) (L₄ : List E₄) (h₁ : List (LinkEv _ _))
      (h₂ : List (IpEv Q₂ A₂)) (hp : List (PairLog Q₃ X₃ _ _)) (h₃ : List (TcpEv Q₃ X₃))
      (h₄ : List (UdpEv _ _)) (hd : fictionet_core.layer.Header IpReq)
      (ipHd : fictionet_core.layer.Header LinkReq) (mac : Std.Array U8 6#usize),
      Rel₁ st.link l₁ h₁ ∧ Rel₂ st.ip l₂ h₂ ∧ Rel₃ tcp l₃ h₃ ∧ Rel₄ u₁ L₄ h₄ ∧ DJoins h₁ h₂ hp h₃ h₄ H ∧
      Stamped r₁ (bottoms g) st.last_now l₁ ∧ Stamped r₂ (middles g) st.last_now l₂ ∧
      Stamped r₃ (firsts g) st.last_now l₃ ∧ Stamped r₄ (seconds g) st.last_now L₄ ∧
      (∀ out : Slice U8, out.length = hd.len.val → ∃ u₂ out' es',
        (udpTakes umem).LayerInst.emit u₁ st.last_now out = ok (u₂, out') ∧ out'.length = hd.len.val ∧
        Rel₄ u₂ (L₄ ++ es') (h₄ ++ [.down (.unit hd.requested out'.val)]) ∧
        r₄.At (r₄.clock L₄ st.last_now) es' ∧
        OnTime r₄ L₄ es' (r₄.clock L₄ st.last_now) (r₄.clock L₄ st.last_now)) ∧
      sz₂ hd.requested hd.len.val ∧
      ipTakes.LayerInst.header st.ip hd.requested = ok (.Now ipHd) ∧
      fictionet_layer_link.Link.send_to
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        st.link ipHd.requested = ok (.Now mac, st₁.link) ∧
      st₁.ip = st.ip ∧ st₁.last_now = st.last_now ∧ st₁.link_due = st.link_due ∧
      plan.hdr_len.val = 14 + ipHd.len.val ∧ plan.total.val = plan.hdr_len.val + hd.len.val ∧
      plan.frame_len.val = max 60 plan.total.val ∧ plan.mac = mac ∧ plan.ip_request = hd.requested ∧
      plan.link_request = ipHd.requested := by
  obtain ⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩ := hg
  obtain ⟨o, u₁'', es, hpr', i₄₁, at', clSome, -⟩ := m₄.prepare st.last_now i₄
  rw [hpr] at hpr'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpr')
  obtain ⟨-, szd, on, emitC, -, -⟩ := clSome hd₀ rfl
  obtain ⟨a, ha, -, -, -⟩ := m₂.header hd₀.requested i₂
  have ha' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      st.ip hd₀.requested = ok a := ha
  rw [StackEffect.Tx.prepare_udp_eth_unit_eq, ha', bind_ok] at hc
  cases a with
  | Later =>
    simp only at hc
    obtain ⟨_, -, hc⟩ := bind_ok_inv hc
    obtain ⟨_, -, hc⟩ := bind_ok_inv hc
    cases (Prod.mk.inj (Result.ok_injective hc)).1
  | Never why =>
    simp only at hc
    obtain ⟨_, -, hc⟩ := bind_ok_inv hc
    obtain ⟨_, -, hc⟩ := bind_ok_inv hc
    cases (Prod.mk.inj (Result.ok_injective hc)).1
  | Now ipHd =>
    simp only at hc
    obtain ⟨⟨sto, l⟩, hs, hc⟩ := bind_ok_inv hc
    simp only [Aeneas.Std.uncurry] at hc
    cases sto with
    | Later =>
      rw [StackEffect.Tx.prepare_udp_unresolved_eth_eq] at hc
      obtain ⟨_, -, hc⟩ := bind_ok_inv hc
      obtain ⟨_, -, hc⟩ := bind_ok_inv hc
      obtain ⟨_, -, hc⟩ := bind_ok_inv hc
      split at hc <;> cases (Prod.mk.inj (Result.ok_injective hc)).1
    | Never why =>
      obtain ⟨_, -, hc⟩ := bind_ok_inv hc
      obtain ⟨_, -, hc⟩ := bind_ok_inv hc
      cases (Prod.mk.inj (Result.ok_injective hc)).1
    | Now mac =>
      obtain ⟨n1, hn1, hc⟩ := bind_ok_inv hc
      obtain ⟨n2, hn2, hc⟩ := bind_ok_inv hc
      have v1 := add_ok_val hn1
      have v2 := add_ok_val hn2
      have h14 : fictionet_layer_link.HEADER.val = 14 := by unfold fictionet_layer_link.HEADER; rfl
      have h60 : fictionet_layer_link.MIN_FRAME.val = 60 := by
        unfold fictionet_layer_link.MIN_FRAME; rfl
      split at hc
      · rename_i hlt
        have := Result.ok_injective hc
        simp only [Prod.mk.injEq] at this
        obtain ⟨hplan, rfl, rfl⟩ := this
        cases hplan
        have hlt' : n2.val < 60 := by have := hlt; rw [← h60]; exact this
        refine ⟨l₁, l₂, l₃, l₄ ++ es, h₁, h₂, hp, h₃, h₄, hd₀, ipHd, mac, i₁, i₂, i₃, i₄₁, j, t₁, t₂, t₃,
          stamped_grow t₄ at' on, emitC, szd, ha, hs, rfl, rfl, rfl, by show n1.val = _; rw [v1, h14], v2,
          ?_, rfl, rfl, rfl⟩
        show fictionet_layer_link.MIN_FRAME.val = max 60 n2.val
        rw [h60]
        omega
      · rename_i hlt
        have := Result.ok_injective hc
        simp only [Prod.mk.injEq] at this
        obtain ⟨hplan, rfl, rfl⟩ := this
        cases hplan
        have hlt' : ¬ n2.val < 60 := by intro h; apply hlt; show n2.val < _; rw [h60]; exact h
        refine ⟨l₁, l₂, l₃, l₄ ++ es, h₁, h₂, hp, h₃, h₄, hd₀, ipHd, mac, i₁, i₂, i₃, i₄₁, j, t₁, t₂, t₃,
          stamped_grow t₄ at' on, emitC, szd, ha, hs, rfl, rfl, rfl, by show n1.val = _; rw [v1, h14], v2,
          ?_, rfl, rfl, rfl⟩
        show n2.val = max 60 n2.val
        omega

/-- **What a planned Ethernet emit stands on**, from `prepare_udp_eth`. -/
theorem udp_eth_prepare_emit
    (m₂ : Machines.Calls.MeetsRfc ipTakes ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    {st : Stack} {tcp : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {u : fictionet_layer_udp.Udp UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hg : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip tcp u H)
    {plan : tx.EthPlan} {st₁ : Stack} {u₁ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hc : tx.Stack.prepare_udp_eth umem st u = ok (.Emit plan, st₁, u₁)) :
    ∃ (l₁ : List E₁) (l₂ : List E₂) (l₃ : List E₃) (L₄ : List E₄) (h₁ : List (LinkEv _ _))
      (h₂ : List (IpEv Q₂ A₂)) (hp : List (PairLog Q₃ X₃ _ _)) (h₃ : List (TcpEv Q₃ X₃))
      (h₄ : List (UdpEv _ _)) (hd : fictionet_core.layer.Header IpReq)
      (ipHd : fictionet_core.layer.Header LinkReq) (mac : Std.Array U8 6#usize),
      Rel₁ st.link l₁ h₁ ∧ Rel₂ st.ip l₂ h₂ ∧ Rel₃ tcp l₃ h₃ ∧ Rel₄ u₁ L₄ h₄ ∧ DJoins h₁ h₂ hp h₃ h₄ H ∧
      Stamped r₁ (bottoms g) st.last_now l₁ ∧ Stamped r₂ (middles g) st.last_now l₂ ∧
      Stamped r₃ (firsts g) st.last_now l₃ ∧ Stamped r₄ (seconds g) st.last_now L₄ ∧
      (∀ out : Slice U8, out.length = hd.len.val → ∃ u₂ out' es',
        (udpTakes umem).LayerInst.emit u₁ st.last_now out = ok (u₂, out') ∧ out'.length = hd.len.val ∧
        Rel₄ u₂ (L₄ ++ es') (h₄ ++ [.down (.unit hd.requested out'.val)]) ∧
        r₄.At (r₄.clock L₄ st.last_now) es' ∧
        OnTime r₄ L₄ es' (r₄.clock L₄ st.last_now) (r₄.clock L₄ st.last_now)) ∧
      sz₂ hd.requested hd.len.val ∧
      ipTakes.LayerInst.header st.ip hd.requested = ok (.Now ipHd) ∧
      fictionet_layer_link.Link.send_to
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        st.link ipHd.requested = ok (.Now mac, st₁.link) ∧
      st₁.ip = st.ip ∧ st₁.last_now = st.last_now ∧ st₁.link_due = st.link_due ∧
      plan.hdr_len.val = 14 + ipHd.len.val ∧ plan.total.val = plan.hdr_len.val + hd.len.val ∧
      plan.frame_len.val = max 60 plan.total.val ∧ plan.mac = mac ∧ plan.ip_request = hd.requested ∧
      plan.link_request = ipHd.requested := by
  have hg₀ := hg
  obtain ⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩ := hg
  obtain ⟨o, u₁', es, hpr, i₄₁, at', -, clNone⟩ := m₄.prepare st.last_now i₄
  have hpr' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      umem u st.last_now = ok (o, u₁') := hpr
  rw [StackEffect.Tx.prepare_udp_eth_eq, hpr', bind_ok] at hc
  simp only [Aeneas.Std.uncurry] at hc
  cases o with
  | some hd => exact udp_eth_unit_emit m₂ m₄ hg₀ hpr hc
  | none =>
    have t₄' := stamped_grow t₄ at' (onTime_of_next (clNone rfl).1)
    rw [StackEffect.Tx.prepare_udp_after_link_failure_eq] at hc
    by_cases hf : st.link_failed = true
    swap
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hc
      cases (Prod.mk.inj (Result.ok_injective hc)).1
    simp only [hf, ↓reduceIte] at hc
    by_cases hmax : u₁'.deferred_at = core.num.U64.MAX
    · simp only [hmax, ↓reduceIte] at hc
      cases (Prod.mk.inj (Result.ok_injective hc)).1
    simp only [hmax, ↓reduceIte] at hc
    obtain ⟨u₂, hub, i₄₂⟩ := m₄.unblocked i₄₁
    have hub' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        umem u₁' = ok u₂ := hub
    rw [hub', bind_ok] at hc
    have g₂ : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip tcp u₂ H :=
      ⟨l₁, l₂, l₃, l₄ ++ es, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄₂, j, t₁, t₂, t₃, t₄'⟩
    obtain ⟨o', u₃, -, hpr₂, -⟩ := m₄.prepare st.last_now i₄₂
    have hpr₂' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        umem u₂ st.last_now = ok (o', u₃) := hpr₂
    rw [hpr₂', bind_ok] at hc
    simp only [Aeneas.Std.uncurry] at hc
    cases o' with
    | none => cases (Prod.mk.inj (Result.ok_injective hc)).1
    | some hd =>
      obtain ⟨l₁, l₂, l₃, L₄, h₁, h₂, hp, h₃, h₄, hd, ipHd, mac, rest⟩ :=
        udp_eth_unit_emit (st := { st with link_failed := false }) m₂ m₄ g₂ hpr₂ hc
      exact ⟨l₁, l₂, l₃, L₄, h₁, h₂, hp, h₃, h₄, hd, ipHd, mac, rest⟩

end StackDriven
