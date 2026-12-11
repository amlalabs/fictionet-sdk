import StackProofs.Lemmas.Driven.DeliverFrame
import StackProofs.Lemmas.Driven.Fast
import StackProofs.Effect.Ingress.DeliverFrameEth
import StackProofs.Effect.Ingress.DeliverFrameSlow
import CallTime

/-! # Step `deliverEth`: a received frame on Ethernet

`net` hands a frame received on an Ethernet link to
`Stack::deliver_frame_eth` (`StackDriven.Call.deliverEth`): a unicast IPv4
frame of 60 to 1996 octets to the link's address, within the receive limit,
goes straight to IP and the upper (`fastTail`, octets after the 14-octet
header); any other frame through `deliver_frame`. The link's `arrive` would
hand that packet up and change nothing (bridge L4, `BridgeL4`, a hypothesis
until lane `rebuild/opus-stagea-c-t-l` posts it).

`deliver_eth_returns`: from a related state the call returns, on any frame.
`deliver_eth_keeps`: on Ethernet (`net` calls it only there,
`poll_medium::<false>`), a delivery that returned keeps the relation, the
frame came to the link from below and nothing went down. Hypotheses as
`deliver_keeps`, and `BridgeL4`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

local notation "LKM" =>
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

namespace StackDriven

variable {R MB : Usize}

private theorem slice_idx (frame : Slice U8) (k : Usize) (hk : k.val < frame.val.length) :
    Slice.index_usize frame k = ok frame.val[k.val]! := by
  have h := Slice.index_usize_spec frame k (by simpa [Slice.length] using hk)
  cases e : Slice.index_usize frame k with
  | ret v =>
    rw [e] at h
    simp at h
    rw [h, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  | vis _ _ => rw [e] at h; simp at h
  | div => rw [e] at h; simp at h

private theorem array_idx (a : Std.Array U8 6#usize) (k : Usize) (hk : k.val < 6) :
    Std.Array.index_usize a k = ok a.val[k.val]! := by
  have hl : k.val < a.val.length := by rw [a.property]; simpa using hk
  simp [Std.Array.index_usize, List.getElem?_eq_getElem hl, List.getElem!_eq_getElem?_getD]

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

/-- **`deliverEth` keeps the relation**, on Ethernet. -/
theorem deliver_eth_keeps
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ptb : PathTooBigCall ipApi)
    (m₃ : Machines.Calls.MeetsRfc tcpTakes tcpApi r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (nh₃ : NeverHeld tcpTakes Rel₃) (nh₄ : NeverHeld (udpTakes umem) Rel₄)
    (nr₁ : NeverRefused linkTakes Rel₁)
    (tb₂ : TakeTooBigKeeps tmem Rel₃) (com : ReleaseNoneCommutes R MB) (ko : IpKeepsOwn R MB)
    (lk : LinkKeepsOwn) (drain : DrainLinkUpKeeps r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄)
    (l4 : BridgeL4)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) (at₃ : TcpAt tcpTakes tmem s.up.device_ip_mtu)
    (hmed : s.stack.link.medium = .Ethernet)
    {frame : Slice U8} {st' : Stack R MB} {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    (hc : Stack.deliver_frame_eth (transportsUpper tmem umem) s.stack s.up frame = ok (st', up')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now ⟨st', up'⟩ H' ∧
      Crossed (.took true frame) H H' := by
  obtain ⟨hg, o⟩ := Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  -- the slow path is `deliver_frame`
  have slow : Stack.deliver_frame (transportsUpper tmem umem) s.stack s.up frame = ok (st', up') →
      ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now ⟨st', up'⟩ H' ∧
        Crossed (.took true frame) H H' := by
    intro hc'
    obtain ⟨H', hg', del, hn, hmtu, lk', ko', due⟩ :=
      deliver_frame_grown m₁ m₂ ptb m₃ m₄ nh₃ nh₄ nr₁ tb₂ com ko lk drain at₃ hg hc'
    rw [hmed] at del
    exact ⟨H', Grown.finish (s := ⟨st', up'⟩) hg'
      (own_after (s' := ⟨st', up'⟩) o hn hmtu lk' ko' due), del⟩
  rw [StackEffect.deliver_frame_eth_eq] at hc
  by_cases h60 : Slice.len frame ≥ fictionet_layer_link.MIN_FRAME
  swap
  · simp only [h60, ↓reduceIte, StackEffect.deliver_frame_slow_eq] at hc
    exact slow hc
  simp only [h60, ↓reduceIte] at hc
  by_cases h1996 : Slice.len frame ≤ 1996#usize
  swap
  · simp only [h1996, ↓reduceIte, StackEffect.deliver_frame_slow_eq] at hc
    exact slow hc
  have hrl : fictionet_layer_link.Link.impl.receive_limit LKM s.stack.link =
      ok s.stack.link.receive_limit := rfl
  simp only [h1996, ↓reduceIte, hrl, bind_ok] at hc
  by_cases hl : Slice.len frame ≤ s.stack.link.receive_limit
  swap
  · simp only [hl, ↓reduceIte, StackEffect.deliver_frame_slow_eq] at hc
    exact slow hc
  have hlen : 60 ≤ frame.val.length := by
    have : (fictionet_layer_link.MIN_FRAME).val ≤ (Slice.len frame).val := h60
    unfold fictionet_layer_link.MIN_FRAME at this
    simpa [Slice.len] using this
  simp only [hl, ↓reduceIte, slice_idx frame 12#usize (by simp; omega),
    slice_idx frame 13#usize (by simp; omega), slice_idx frame 0#usize (by simp; omega),
    slice_idx frame 1#usize (by simp; omega), slice_idx frame 2#usize (by simp; omega),
    slice_idx frame 3#usize (by simp; omega), slice_idx frame 4#usize (by simp; omega),
    slice_idx frame 5#usize (by simp; omega), array_idx s.stack.link.address 0#usize (by simp),
    array_idx s.stack.link.address 1#usize (by simp), array_idx s.stack.link.address 2#usize (by simp),
    array_idx s.stack.link.address 3#usize (by simp), array_idx s.stack.link.address 4#usize (by simp),
    array_idx s.stack.link.address 5#usize (by simp), lift, bind_ok] at hc
  split at hc
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨b12, b13⟩, odd⟩, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩ := hcond
    have hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) frame
        { start := fictionet_layer_link.HEADER } = ok (frame.drop 14#usize) := by
      unfold fictionet_layer_link.HEADER
      simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
        show 14 ≤ frame.val.length by omega]
    rw [hsub, bind_ok] at hc
    have hc' : fastTail tmem umem s.stack s.up (frame.drop 14#usize) = ok (st', up') := hc
    have behind : (callNow s.stack.last_now).val ≤ s.stack.link.now.val := by
      rw [callNow_val, o.link_clock hmed]
      rfl
    have fits : ¬ Slice.len frame > s.stack.link.receive_limit := by
      have : (Slice.len frame).val ≤ s.stack.link.receive_limit.val := hl
      show ¬ s.stack.link.receive_limit.val < (Slice.len frame).val
      omega
    have short : (⟨frame⟩ : Frame).bytes.length ≤ 1996 := by
      have : (Slice.len frame).val ≤ 1996 := h1996
      simpa [Slice.len, Slice.length] using this
    have ours : ∀ i < 6, (⟨frame⟩ : Frame).bytes.val[i]! = s.stack.link.address.val[i]! := by
      intro i hi
      match i, hi with
      | 0, _ => exact a0
      | 1, _ => exact a1
      | 2, _ => exact a2
      | 3, _ => exact a3
      | 4, _ => exact a4
      | 5, _ => exact a5
      | n + 6, h => exact absurd h (by omega)
    have uni : ((⟨frame⟩ : Frame).bytes.val[0]!).val % 2 = 0 := by
      have := congrArg UScalar.val odd
      simp only [UScalar.val_and] at this
      have one : (1#u8 : U8).val = 1 := rfl
      rw [one, Nat.and_one_is_mod] at this
      simpa using this
    obtain ⟨sub, hsv, arr⟩ := l4 s.stack.link s.stack.last_now ⟨frame⟩ hmed behind
      (by simpa [Slice.length] using hlen) short fits ours uni b12 b13
    have e : sub = frame.drop 14#usize := by
      apply Slice.ext
      rw [hsv]
      simp
    subst e
    obtain ⟨H', hg', c', d', hn, o'⟩ :=
      fast_keeps m₁ m₂ ptb m₃ m₄ nh₃ nh₄ tb₂ com ko at₃ hg o ⟨frame⟩ _ arr hc'
    have padded : frame.val = pad fictionet_layer_link.MIN_FRAME.val frame.val := by
      unfold fictionet_layer_link.MIN_FRAME
      rw [pad_of_le]
      simpa using hlen
    exact ⟨H', Grown.finish (s := ⟨st', up'⟩) hg' o', ⟨⟨_, c', fun _ => padded, fun _ => rfl⟩, d'⟩⟩
  · rw [StackEffect.deliver_frame_slow_eq] at hc
    exact slow hc

/-- **`deliverEth` returns** from a related state, on any frame. -/
theorem deliver_eth_returns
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
    ∃ r, Stack.deliver_frame_eth (transportsUpper tmem umem) s.stack s.up frame = ok r := by
  obtain ⟨hg, -⟩ := Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  have slow := deliver_frame_returns m₁ m₂ ptb m₃ m₄ nh₃ nh₄ nr₁ tb₂ com ko lk drain at₃ hg frame
  rw [StackEffect.deliver_frame_eth_eq]
  by_cases h60 : Slice.len frame ≥ fictionet_layer_link.MIN_FRAME
  swap
  · simp only [h60, ↓reduceIte, StackEffect.deliver_frame_slow_eq]
    exact slow
  simp only [h60, ↓reduceIte]
  by_cases h1996 : Slice.len frame ≤ 1996#usize
  swap
  · simp only [h1996, ↓reduceIte, StackEffect.deliver_frame_slow_eq]
    exact slow
  have hrl : fictionet_layer_link.Link.impl.receive_limit LKM s.stack.link =
      ok s.stack.link.receive_limit := rfl
  simp only [h1996, ↓reduceIte, hrl, bind_ok]
  by_cases hl : Slice.len frame ≤ s.stack.link.receive_limit
  swap
  · simp only [hl, ↓reduceIte, StackEffect.deliver_frame_slow_eq]
    exact slow
  have hlen : 60 ≤ frame.val.length := by
    have : (fictionet_layer_link.MIN_FRAME).val ≤ (Slice.len frame).val := h60
    unfold fictionet_layer_link.MIN_FRAME at this
    simpa [Slice.len] using this
  simp only [hl, ↓reduceIte, slice_idx frame 12#usize (by simp; omega),
    slice_idx frame 13#usize (by simp; omega), slice_idx frame 0#usize (by simp; omega),
    slice_idx frame 1#usize (by simp; omega), slice_idx frame 2#usize (by simp; omega),
    slice_idx frame 3#usize (by simp; omega), slice_idx frame 4#usize (by simp; omega),
    slice_idx frame 5#usize (by simp; omega), array_idx s.stack.link.address 0#usize (by simp),
    array_idx s.stack.link.address 1#usize (by simp), array_idx s.stack.link.address 2#usize (by simp),
    array_idx s.stack.link.address 3#usize (by simp), array_idx s.stack.link.address 4#usize (by simp),
    array_idx s.stack.link.address 5#usize (by simp), lift, bind_ok]
  split
  · have hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) frame
        { start := fictionet_layer_link.HEADER } = ok (frame.drop 14#usize) := by
      unfold fictionet_layer_link.HEADER
      simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
        show 14 ≤ frame.val.length by omega]
    rw [hsub, bind_ok]
    exact fast_returns m₂ ptb m₃ m₄ nh₃ nh₄ tb₂ com ko at₃ hg _
  · rw [StackEffect.deliver_frame_slow_eq]
    exact slow

end StackDriven
