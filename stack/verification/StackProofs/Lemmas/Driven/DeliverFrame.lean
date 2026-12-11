import StackProofs.Lemmas.Driven.FrameMatch
import StackProofs.Lemmas.Driven.ShortPad
import StackProofs.Effect.Ingress.IsCompleteShortEth
import StackProofs.Lemmas.Driven.ShortCheck

/-! # `Stack::deliver_frame` keeps the parts

`deliver_frame_grown`: from the parts grown at the stack's time, a delivery
`deliver_frame` that returned keeps them grown at that time; the frame shown
(a complete short Ethernet frame padded to 60 octets, ruling S5) came to the
link from below and nothing went down (`Delivered`); the stack's time, the
device MTU and what `Own` reads of the link and IP are kept; the link's
deadline is synced. Shared by the steps `deliver`, `deliverIp` and
`deliverEth` (their slow paths are `deliver_frame`). -/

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
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
    List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop}

/-- **A delivery keeps the parts grown.** -/
theorem deliver_frame_grown
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ptb : PathTooBigCall ipApi)
    (m₃ : Machines.Calls.MeetsRfc tcpTakes tcpApi r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (nh₃ : NeverHeld tcpTakes Rel₃) (nh₄ : NeverHeld (udpTakes umem) Rel₄)
    (nr₁ : NeverRefused linkTakes Rel₁)
    (tb₂ : TakeTooBigKeeps tmem Rel₃) (com : ReleaseNoneCommutes R MB) (ko : IpKeepsOwn R MB)
    (lk : LinkKeepsOwn) (drain : DrainLinkUpKeeps r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄)
    {st : (Stack R MB)} {up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    (at₃ : TcpAt tcpTakes tmem up.device_ip_mtu) {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hg : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip up.tcp up.udp H)
    {frame : Slice U8} {st' : (Stack R MB)} {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    (hc : Stack.deliver_frame (transportsUpper tmem umem) st up frame = ok (st', up')) :
    ∃ H', Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st'.link st'.ip up'.tcp up'.udp H' ∧
      Delivered (isEthernet st.link.medium) frame H H' ∧
      st'.last_now = st.last_now ∧ up'.device_ip_mtu = up.device_ip_mtu ∧
      LinkOwnKept st.link st'.link st.last_now ∧ IpOwnKept st.ip st'.ip st.last_now ∧
      st'.link_due.val = min st'.link.due.val st'.link.arp_due.val := by
  have body : ∀ {w : Slice U8}, frameBody tmem umem st up w = ok (st', up') →
      ∃ H', Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st'.link st'.ip up'.tcp up'.udp H' ∧
        came H' = came H ++ [.record ⟨w⟩] ∧ downs H' = downs H ∧
        st'.last_now = st.last_now ∧ up'.device_ip_mtu = up.device_ip_mtu ∧
        LinkOwnKept st.link st'.link st.last_now ∧ IpOwnKept st.ip st'.ip st.last_now ∧
        st'.link_due.val = min st'.link.due.val st'.link.arp_due.val := by
    intro w hw
    obtain ⟨st'', up'', H', hb, rest⟩ :=
      frame_body_keeps m₁ m₂ ptb m₃ m₄ nh₃ nh₄ nr₁ tb₂ com ko lk drain at₃ hg w
    rw [hb] at hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hw)
    exact ⟨H', rest⟩
  rw [StackEffect.deliver_frame_eq] at hc
  cases hmed : st.link.medium with
  | Ethernet =>
    have hl : { st.link with medium := fictionet_layer_link.Medium.Ethernet } = st.link := by
      rw [← hmed]
    simp only [hmed, bind_ok, Aeneas.Std.uncurry, ↓reduceIte] at hc
    obtain ⟨b1, hb1, hc⟩ := bind_ok_inv hc
    cases b1 with
    | true =>
      simp only [↓reduceIte, hl] at hc
      rw [frameBody_short] at hc
      have hlen : frame.val.length < 60 :=
        ((StackDifftest.short_eth_pad_sound_and_runt_rejected_rfc frame).1 hb1).2
      obtain ⟨out, hout, hval⟩ := short_pad frame hlen _ 0#usize (Std.Array.repeat 60#usize 0#u8) rfl
        (by simp) (by simp [Std.Array.repeat])
      have hidx : core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice U8)) out () = ok out.to_slice := rfl
      rw [hout, bind_ok, hidx, bind_ok] at hc
      obtain ⟨H', hg', c', d', rest⟩ := body hc
      refine ⟨H', hg', ⟨⟨⟨out.to_slice⟩, c', fun _ => ?_, fun h => absurd ⟨rfl, hb1⟩ h⟩, d'⟩, rest⟩
      show out.to_slice.val = pad fictionet_layer_link.MIN_FRAME.val frame.val
      unfold fictionet_layer_link.MIN_FRAME
      simpa using hval
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hl] at hc
      obtain ⟨H', hg', c', d', rest⟩ := body (w := frame) hc
      exact ⟨H', hg', ⟨⟨⟨frame⟩, c', fun h => by simp [hb1] at h, fun _ => rfl⟩, d'⟩, rest⟩
  | Ip =>
    have hl : { st.link with medium := fictionet_layer_link.Medium.Ip } = st.link := by
      rw [← hmed]
    simp only [hmed, bind_ok, Aeneas.Std.uncurry, Bool.false_eq_true, ↓reduceIte, hl] at hc
    obtain ⟨H', hg', c', d', rest⟩ := body (w := frame) hc
    exact ⟨H', hg', ⟨⟨⟨frame⟩, c', fun h => by simp [isEthernet] at h, fun _ => rfl⟩, d'⟩, rest⟩

/-- **A delivery returns** from the parts grown at the stack's time. -/
theorem deliver_frame_returns
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ptb : PathTooBigCall ipApi)
    (m₃ : Machines.Calls.MeetsRfc tcpTakes tcpApi r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (nh₃ : NeverHeld tcpTakes Rel₃) (nh₄ : NeverHeld (udpTakes umem) Rel₄)
    (nr₁ : NeverRefused linkTakes Rel₁)
    (tb₂ : TakeTooBigKeeps tmem Rel₃) (com : ReleaseNoneCommutes R MB) (ko : IpKeepsOwn R MB)
    (lk : LinkKeepsOwn) (drain : DrainLinkUpKeeps r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄)
    {st : (Stack R MB)} {up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    (at₃ : TcpAt tcpTakes tmem up.device_ip_mtu) {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hg : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip up.tcp up.udp H)
    (frame : Slice U8) : ∃ r, Stack.deliver_frame (transportsUpper tmem umem) st up frame = ok r := by
  have body : ∀ w, ∃ r, frameBody tmem umem st up w = ok r := fun w => by
    obtain ⟨st', up', _, hb, -⟩ := frame_body_keeps m₁ m₂ ptb m₃ m₄ nh₃ nh₄ nr₁ tb₂ com ko lk drain at₃ hg w
    exact ⟨_, hb⟩
  rw [StackEffect.deliver_frame_eq]
  cases hmed : st.link.medium with
  | Ethernet =>
    have hl : { st.link with medium := fictionet_layer_link.Medium.Ethernet } = st.link := by
      rw [← hmed]
    obtain ⟨b, hb⟩ := short_check_returns frame
    simp only [bind_ok, Aeneas.Std.uncurry, ↓reduceIte, hb]
    cases b with
    | true =>
      simp only [↓reduceIte, hl]
      rw [frameBody_short]
      have hlen : frame.val.length < 60 :=
        ((StackDifftest.short_eth_pad_sound_and_runt_rejected_rfc frame).1 hb).2
      obtain ⟨out, hout, -⟩ := short_pad frame hlen _ 0#usize (Std.Array.repeat 60#usize 0#u8) rfl
        (by simp) (by simp [Std.Array.repeat])
      have hidx : core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice U8)) out () = ok out.to_slice := rfl
      rw [hout, bind_ok, hidx, bind_ok]
      exact body _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hl]
      exact body frame
  | Ip =>
    have hl : { st.link with medium := fictionet_layer_link.Medium.Ip } = st.link := by
      rw [← hmed]
    simp only [bind_ok, Aeneas.Std.uncurry, Bool.false_eq_true, ↓reduceIte, hl]
    exact body frame

end StackDriven
