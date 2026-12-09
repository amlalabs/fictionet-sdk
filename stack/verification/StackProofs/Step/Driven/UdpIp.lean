import StackProofs.Lemmas.Driven.UdpIpPrepare
import StackProofs.Lemmas.Driven.OwnAfter

/-! # Step `udpIp`: UDP's datagram planned for a bare IP link

`net`'s `drain_udp_tx_body` asks `Stack::prepare_udp_ip` for UDP's next
datagram (`StackDriven.Call.udpIp`), and may stop there (no transmit buffer).
IP's header is asked first, then the link's family (`tx_ip_header`,
RULINGS_DS34).

* `udp_ip_returns`: from a related state the prepare returns (the plan's
  lengths fit a `usize`: IP's and UDP's header bounds `b₂ + b₄` do).
* `udp_ip_keeps`: it keeps the relation, and nothing crosses the outer
  sides. Hypotheses: the layers' `MeetsRfc`, `IpHeaderFacts`, `PullClears`
  (bridge U1), `IpKeepsOwn`. -/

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

/-- **`udpIp` keeps the relation.** -/
theorem udp_ip_keeps
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc ipTakes ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (hf : IpHeaderFacts Rel₂) (pc : PullClears umem Rel₄) (ko : IpKeepsOwn)
    {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    {step : tx.UdpIpStep} {st' : Stack} {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hc : tx.Stack.prepare_udp_ip umem s.stack s.up.udp = ok (step, st', udp')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
        ⟨st', { s.up with udp := udp' }⟩ H' ∧ Crossed .quiet H H' := by
  obtain ⟨hg, o⟩ := Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  obtain ⟨H', hg', q, est, kip⟩ := udp_ip_prepare_grown m₁ m₂ m₄ hf pc ko hg hc
  refine ⟨H', Grown.finish (s := ⟨st', { s.up with udp := udp' }⟩) hg' ?_, q⟩
  have hl : st'.link = s.stack.link := by rw [est]
  have hn : st'.last_now = s.stack.last_now := by rw [est]
  have hd : st'.link_due = s.stack.link_due := by rw [est]
  refine own_after (s' := ⟨st', { s.up with udp := udp' }⟩) o hn rfl
    (by show LinkOwnKept s.stack.link st'.link _; rw [hl]; exact LinkOwnKept.refl _ _) kip ?_
  show st'.link_due.val = min st'.link.due.val st'.link.arp_due.val
  rw [hd, hl]
  exact o.link_due

/-- **`udpIp` returns** from a related state. -/
theorem udp_ip_returns
    (m₂ : Machines.Calls.MeetsRfc ipTakes ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (pc : PullClears umem Rel₄) (hb : b₂ + b₄ ≤ Usize.max)
    {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) :
    ∃ r, tx.Stack.prepare_udp_ip umem s.stack s.up.udp = ok r := by
  obtain ⟨⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩, -⟩ :=
    Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  obtain ⟨o, u₁, es, hpr, i₄₁, at', clSome, -⟩ := m₄.prepare s.stack.last_now i₄
  have hpr' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      umem s.up.udp s.stack.last_now = ok (o, u₁) := hpr
  rw [StackEffect.Tx.prepare_udp_ip_eq, hpr', bind_ok]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some hd =>
    obtain ⟨hlen, -, on, -, unsentC, deferC⟩ := clSome hd rfl
    obtain ⟨o₂, ho₂, nowC, -, -⟩ := m₂.header hd.requested i₂
    obtain ⟨r, hr'⟩ := tx_ip_header_returns ho₂
    obtain ⟨a, ha, cases⟩ := tx_ip_header_cases hr'
    rw [ho₂] at ha
    obtain rfl := Result.ok_injective ha
    simp only [Aeneas.Std.uncurry, hr', bind_ok]
    cases r with
    | Now ipHd =>
      have hnow : o₂ = .Now ipHd ∨ True := Or.inr trivial
      clear hnow
      have hip : ipHd.len.val ≤ b₂ := by
        rcases cases with ⟨-, rfl⟩ | ⟨-, ⟨⟨hd', e⟩, ee⟩ | ⟨-, rfl⟩⟩
        · exact (nowC ipHd rfl).1
        · cases ee
        · exact (nowC ipHd rfl).1
      obtain ⟨n, hn, -⟩ := StackDifftest.ok_of_spec (Usize.add_spec (x := ipHd.len) (y := hd.len)
        (by scalar_tac))
      rw [hn, bind_ok]
      exact ⟨_, rfl⟩
    | Later =>
      obtain ⟨ip', -, hw, -⟩ := m₂.want s.stack.last_now hd.requested i₂
      obtain ⟨u₂, -, hdf, -⟩ := deferC
      have hw' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          s.stack.ip s.stack.last_now hd.requested = ok ip' := hw
      have hdf' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
          umem u₁ s.stack.last_now = ok u₂ := hdf
      rw [hw', bind_ok, hdf', bind_ok]
      exact ⟨_, rfl⟩
    | Never why =>
      obtain ⟨u₂, es', hu, i₄₂, at'', on''⟩ := unsentC why
      have hu' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
          umem u₁ s.stack.last_now why = ok u₂ := hu
      obtain ⟨u₃, -, -, hd₃, -⟩ := udp_drain_keeps (Q₂ := Q₂) (A₂ := A₂) (Q₃ := Q₃) (X₃ := X₃) m₄ pc
        i₄₂ (stamped_grow (stamped_grow t₄ at' on) at'' on'')
      rw [hu', bind_ok, hd₃, bind_ok]
      exact ⟨_, rfl⟩

end StackDriven
