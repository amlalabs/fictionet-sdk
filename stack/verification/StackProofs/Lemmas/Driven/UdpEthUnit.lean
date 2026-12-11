import StackProofs.Lemmas.Driven.UdpIpPrepare
import StackProofs.Effect.Tx.PrepareUdpEthUnit
import StackProofs.Effect.Tx.PrepareUdpUnresolvedEth
import StackProofs.Effect.Stack.SyncLinkDue

/-! # UDP's datagram planned for Ethernet: the unit

`prepare_udp_eth_unit` plans the datagram UDP prepared: IP's header, then
the link's decision (`send_to`, bridge L2): an Ethernet frame (the plan),
a hop being resolved (`prepare_udp_unresolved_eth`: the link's `want`, UDP's
`deferred`), or a refusal (UDP's `unsent`, then the drain).

`udp_eth_unit_grown`: from the parts grown at the stack's time and UDP's
`prepare` of `hd`, the unit that returned keeps them grown; nothing crosses;
the stack's time, what `Own` reads of the link and IP, and the synced link
deadline are kept. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

local notation "LKM" =>
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

namespace StackDriven

variable {R MB : Usize}

/-- `sync_link_due` returns, keeps everything but the deadline, and syncs it. -/
theorem sync_keeps (st : (Stack R MB)) : ∃ st₂, Stack.sync_link_due st = ok st₂ ∧ st₂.link = st.link ∧
    st₂.ip = st.ip ∧ st₂.last_now = st.last_now ∧
    st₂.link_due.val = min st₂.link.due.val st₂.link.arp_due.val := by
  rw [StackEffect.sync_link_due_eq]
  by_cases hlt : st.link.due < st.link.arp_due
  · refine ⟨{ st with link_due := st.link.due }, by simp only [hlt, ↓reduceIte], rfl, rfl, rfl, ?_⟩
    have : st.link.due.val < st.link.arp_due.val := hlt
    simp only
    omega
  · refine ⟨{ st with link_due := st.link.arp_due }, by simp only [hlt, ↓reduceIte], rfl, rfl, rfl, ?_⟩
    have : ¬ st.link.due.val < st.link.arp_due.val := hlt
    simp only
    omega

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

/-- What a planning step keeps of the stack: its time, what `Own` reads of
the link and IP, and a synced link deadline. -/
def PlanKept (st st' : (Stack R MB)) : Prop :=
  st'.last_now = st.last_now ∧ LinkOwnKept st.link st'.link st.last_now ∧
    IpOwnKept st.ip st'.ip st.last_now ∧
    (st.link_due.val = min st.link.due.val st.link.arp_due.val →
      st'.link_due.val = min st'.link.due.val st'.link.arp_due.val)

/-- **`prepare_udp_eth_unit` keeps the parts grown.** -/
theorem udp_eth_unit_grown
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (pc : PullClears umem Rel₄) (ko : IpKeepsOwn R MB) (lk : LinkKeepsOwn) (l2 : BridgeL2)
    (sk : SendToKeeps Rel₁)
    {st : (Stack R MB)} {tcp : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {u : fictionet_layer_udp.Udp UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hg : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip tcp u H)
    {hd : fictionet_core.layer.Header IpReq} {u₁ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hpr : (udpTakes umem).LayerInst.prepare u st.last_now = ok (some hd, u₁))
    {step : tx.UdpEthStep} {st' : (Stack R MB)} {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hc : tx.Stack.prepare_udp_eth_unit umem st u₁ st.last_now hd = ok (step, st', udp')) :
    ∃ H', Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st'.link st'.ip tcp udp' H' ∧
      Quietly H H' ∧ PlanKept st st' := by
  obtain ⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩ := hg
  obtain ⟨o, u₁', es, hpr', i₄₁, at', clSome, -⟩ := m₄.prepare st.last_now i₄
  rw [hpr] at hpr'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpr')
  obtain ⟨-, -, on, -, unsentC, deferC⟩ := clSome hd rfl
  have t₄' := stamped_grow t₄ at' on
  obtain ⟨a, ha, nowC, -, neverC⟩ := m₂.header hd.requested i₂
  have ha' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      st.ip hd.requested = ok a := ha
  rw [StackEffect.Tx.prepare_udp_eth_unit_eq, ha', bind_ok] at hc
  -- the refusal of UDP's unit for good, IP's and the link's logs given
  have refused : ∀ (why : Refusal) (l₂' : List E₂) (e₂ : List (IpEv Q₂ A₂))
      (l₁' : List E₁) (e₁ : List (LinkEv _ _)) (st₂ : (Stack R MB)),
      Rel₂ st.ip l₂' (h₂ ++ e₂) → Stamped r₂ (middles g) st.last_now l₂' →
      Rel₁ st.link l₁' (h₁ ++ e₁) → Stamped r₁ (bottoms g) st.last_now l₁' →
      st₂.link = st.link → st₂.ip = st.ip → st₂.last_now = st.last_now →
      st₂.link_due = st.link_due →
      (∀ {hp : List (PairLog Q₃ X₃ _ _)} {H}, DJoins h₁ h₂ hp h₃ h₄ H →
        ∃ ep, DJoins (h₁ ++ e₁) (h₂ ++ e₂) (hp ++ ep) h₃
          (h₄ ++ [.down (.request hd.requested), .unsent why]) H) →
      (do
          let udp1 ←
            fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
              umem u₁ st.last_now why
          let udp2 ← tx.drain_udp_pulls umem udp1 st.last_now
          ok (tx.UdpEthStep.Retry, st₂, udp2)) = ok (step, st', udp') →
      ∃ H', Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st'.link st'.ip tcp udp' H' ∧
        Quietly H H' ∧ PlanKept st st' := by
    intro why l₂' e₂ l₁' e₁ st₂ i₂' t₂' i₁' t₁' el ei en ed jr hrun
    obtain ⟨u₂, es', hu, i₄₂, at'', on''⟩ := unsentC why
    have hu' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
        umem u₁ st.last_now why = ok u₂ := hu
    obtain ⟨u₃, l₄', e₄, hd₃, i₄₃, t₄'', jd⟩ :=
      udp_drain_keeps (Q₂ := Q₂) (A₂ := A₂) (Q₃ := Q₃) (X₃ := X₃) m₄ pc i₄₂ (stamped_grow t₄' at'' on'')
    rw [hu', bind_ok, hd₃, bind_ok] at hrun
    have := Result.ok_injective hrun
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl, rfl⟩ := this
    obtain ⟨ep, j'⟩ := jr j
    obtain ⟨ep', E, j'', c, d⟩ := jd j'
    refine ⟨H ++ E, ⟨l₁', l₂', l₃, l₄', _, _, _, h₃, _, by rw [el]; exact i₁', by rw [ei]; exact i₂', i₃,
      by simpa using i₄₃, j'', t₁', t₂', t₃, t₄''⟩, ⟨by simp [c], by simp [d]⟩, en,
      by rw [el]; exact LinkOwnKept.refl _ _, by rw [ei]; exact IpOwnKept.refl _ _, ?_⟩
    rw [ed, el]
    exact id
  cases a with
  | Later =>
    obtain ⟨ip', es₂, hw, i₂', at₂, on₂⟩ := m₂.want st.last_now hd.requested i₂
    obtain ⟨u₂, es', hdf, i₄₂, at'', on''⟩ := deferC
    have hw' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        st.ip st.last_now hd.requested = ok ip' := hw
    have hdf' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
        umem u₁ st.last_now = ok u₂ := hdf
    simp only [hw', bind_ok, hdf'] at hc
    have := Result.ok_injective hc
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl, rfl⟩ := this
    exact ⟨H, ⟨l₁, l₂ ++ es₂, l₃, l₄ ++ es ++ es', h₁, h₂, _, h₃, _, i₁, i₂', i₃, i₄₂.1,
          joins_second_deferred j _, t₁,
      stamped_grow t₂ at₂ on₂, t₃, stamped_grow t₄' at'' on''⟩, ⟨rfl, rfl⟩, rfl,
      LinkOwnKept.refl _ _, ko.want _ _ _ _ hw, id⟩
  | Never why =>
    obtain ⟨es₂, i₂', at₂, on₂⟩ := neverC why rfl st.last_now
    simp only at hc
    exact refused why (l₂ ++ es₂) _ l₁ [] st i₂' (stamped_grow t₂ at₂ on₂) (by simpa using i₁) t₁
      rfl rfl rfl rfl (fun j => by
        obtain ⟨ep, j'⟩ := joins_ip_never j hd.requested why
        exact ⟨ep, by simpa using j'⟩) hc
  | Now ipHd =>
    obtain ⟨-, -, -, reqC⟩ := nowC ipHd rfl
    simp only at hc
    obtain ⟨⟨sto, l⟩, hs, hc⟩ := bind_ok_inv hc
    simp only [Aeneas.Std.uncurry] at hc
    cases sto with
    | Now mac =>
      obtain ⟨i₁', dueEq, arpEq, kept⟩ := sk _ _ _ _ _ _ i₁ hs
      obtain ⟨len1, -, hc⟩ := bind_ok_inv hc
      obtain ⟨len2, -, hc⟩ := bind_ok_inv hc
      split at hc <;>
      · have := Result.ok_injective hc
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl, rfl⟩ := this
        refine ⟨H, ⟨l₁, l₂, l₃, l₄ ++ es, h₁, h₂, hp, h₃, h₄, i₁', i₂, i₃, i₄₁, j, t₁, t₂, t₃, t₄'⟩,
          ⟨rfl, rfl⟩, rfl, kept _, IpOwnKept.refl _ _, ?_⟩
        intro e
        show st.link_due.val = min l.due.val l.arp_due.val
        rw [dueEq, arpEq]
        exact e
    | Later =>
      obtain ⟨hl, rfl⟩ := l2.later _ _ _ hs
      obtain ⟨link', es₁, hw, i₁', at₁, on₁⟩ := m₁.want st.last_now ipHd.requested i₁
      have hw' : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
          LKM st.link st.last_now ipHd.requested = ok link' := hw
      obtain ⟨u₂, es', hdf, i₄₂, at'', on''⟩ := deferC
      have hdf' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
          umem u₁ st.last_now = ok u₂ := hdf
      obtain ⟨st₂, hsy, sl, si, sn, sd⟩ := sync_keeps { st with link := link' }
      rw [StackEffect.Tx.prepare_udp_unresolved_eth_eq] at hc
      simp only [hw', bind_ok, hsy, hdf'] at hc
      split at hc <;>
      · have := Result.ok_injective hc
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl, rfl⟩ := this
        refine ⟨H, ⟨l₁ ++ es₁, l₂, l₃, l₄ ++ es ++ es', h₁, h₂, _, h₃, _, by rw [sl]; exact i₁',
          by rw [si]; exact i₂, i₃, i₄₂.1, joins_second_deferred j _, stamped_grow t₁ at₁ on₁, t₂, t₃, stamped_grow t₄' at'' on''⟩,
          ⟨rfl, rfl⟩, sn, by rw [sl]; exact lk.want _ _ _ _ hw, by rw [si]; exact IpOwnKept.refl _ _,
          fun _ => sd⟩
    | Never why =>
      obtain ⟨hl, rfl⟩ := l2.never _ _ _ _ hs
      obtain ⟨o₁, ho₁, -, -, neverL⟩ := m₁.header ipHd.requested i₁
      rw [hl] at ho₁
      have eo : fictionet_core.layer.Sending.Never why = o₁ := Result.ok_injective ho₁
      subst eo
      obtain ⟨es₁, i₁', at₁, on₁⟩ := neverL why rfl st.last_now
      obtain ⟨es₂, i₂', at₂, on₂⟩ := reqC st.last_now why
      exact refused why (l₂ ++ es₂) _ (l₁ ++ es₁) _ { st with link := st.link } i₂'
        (stamped_grow t₂ at₂ on₂) i₁' (stamped_grow t₁ at₁ on₁) rfl rfl rfl rfl
        (fun j => joins_link_never j hd.requested ipHd.requested why) hc

end StackDriven
