import StackProofs.Lemmas.Driven.DeliverFrame
import StackProofs.Lemmas.Driven.Fast
import StackProofs.Effect.Ingress.DeliverFrameIp
import StackProofs.Effect.Ingress.DeliverFrameSlow
import LinkLayer.Step.Driven.BareIp

/-! # Step `deliverIp`: a received frame on the IP medium

`net` hands a frame received on a bare IP link to `Stack::deliver_frame_ip`
(`StackDriven.Call.deliverIp`): an IPv4 packet goes straight to IP and the
upper (`fastTail`), an IPv6 one through `deliver_frame`, anything else is
dropped. The bare link's `arrive` would hand the IPv4 packet up whole and
drop the rest, changing nothing (bridge L5, `LinkDriven.arrive_bare_v4`,
`arrive_bare_done`), so the link's log takes the frame either way.

`deliver_ip_returns`: from a related state the call returns, on any frame.
`deliver_ip_keeps`: on a bare IP link (`net` calls it only there,
`poll_medium::<true>`), a delivery that returned keeps the relation and the
frame came to the link from below, nothing going down. Hypotheses as
`deliver_keeps`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

local notation "LKM" =>
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

namespace StackDriven

variable {R MB : Usize}

private theorem slice_is_empty_eq (s : Slice U8) :
    core.slice.Slice.is_empty s = ok (decide (Slice.len s = 0#usize)) := by
  unfold core.slice.Slice.is_empty
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using h
  · intro h
    have := congrArg UScalar.val h
    simpa [Slice.len] using this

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

/-- **`deliverIp` keeps the relation**, on a bare IP link. -/
theorem deliver_ip_keeps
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
    (hmed : s.stack.link.medium = .Ip)
    {frame : Slice U8} {st' : Stack R MB} {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    (hc : Stack.deliver_frame_ip (transportsUpper tmem umem) s.stack s.up frame = ok (st', up')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now ⟨st', up'⟩ H' ∧
      Crossed (.took false frame) H H' := by
  obtain ⟨hg, o⟩ := Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  have shown : Shown false frame (⟨frame⟩ : Frame).bytes.val := ⟨(fun h => by cases h.1), fun _ => rfl⟩
  -- a frame the bare link drops: nothing changes
  have dropped : linkTakes.arrive s.stack.link s.stack.last_now ⟨frame⟩ = ok (.Done, s.stack.link) →
      st' = s.stack → up' = s.up →
      ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now ⟨st', up'⟩ H' ∧
        Crossed (.took false frame) H H' := by
    intro arr e1 e2
    subst e1 e2
    obtain ⟨H', hg', c', d'⟩ := drop_keeps m₁ hg ⟨frame⟩ arr
    exact ⟨H', Grown.finish (s := ⟨s.stack, s.up⟩) hg' o, ⟨⟨_, c', shown⟩, d'⟩⟩
  rw [StackEffect.deliver_frame_ip_eq, slice_is_empty_eq, bind_ok] at hc
  by_cases hz : Slice.len frame = 0#usize
  · simp only [hz, decide_true, ↓reduceIte] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
    have empty : frame.val = [] := by
      have := congrArg UScalar.val hz
      simpa [Slice.len] using this
    exact dropped (LinkDriven.arrive_bare_done LKM s.stack.link hmed _ ⟨frame⟩ (Or.inl empty)) rfl rfl
  simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hc
  have hrl : fictionet_layer_link.Link.impl.receive_limit LKM s.stack.link =
      ok s.stack.link.receive_limit := rfl
  rw [hrl, bind_ok] at hc
  by_cases hl : Slice.len frame ≤ s.stack.link.receive_limit
  swap
  · simp only [hl, ↓reduceIte] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
    have over : Slice.len frame > s.stack.link.receive_limit := by
      have : ¬ (Slice.len frame).val ≤ s.stack.link.receive_limit.val := hl
      show s.stack.link.receive_limit.val < (Slice.len frame).val
      omega
    exact dropped (LinkDriven.arrive_bare_done LKM s.stack.link hmed _ ⟨frame⟩ (Or.inr (Or.inl over)))
      rfl rfl
  simp only [hl, ↓reduceIte] at hc
  have hlen : 0 < frame.val.length := by
    have : (Slice.len frame).val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by simpa using h))
    simpa [Slice.len] using Nat.pos_of_ne_zero this
  obtain ⟨b0, hb0, hb0v⟩ : ∃ b0, Slice.index_usize frame 0#usize = ok b0 ∧ frame.val[0]? = some b0 := by
    have h := Slice.index_usize_spec frame 0#usize (by simpa [Slice.length] using hlen)
    cases e : Slice.index_usize frame 0#usize with
    | ret v =>
      rw [e] at h
      refine ⟨v, rfl, ?_⟩
      simp at h
      rw [h]
      exact List.getElem?_eq_getElem hlen
    | vis _ _ => rw [e] at h; simp at h
    | div => rw [e] at h; simp at h
  obtain ⟨ver, hver, hverv⟩ : ∃ ver, b0 >>> 4#i32 = ok ver ∧ ver.val = b0.val >>> 4 := by
    have h : b0 >>> 4#i32 ⦃ v => v.val = b0.val >>> 4 ⦄ := by step as ⟨v, hv, _⟩; exact hv
    cases e : b0 >>> 4#i32 with
    | ret v => rw [e] at h; exact ⟨v, rfl, by simpa using h⟩
    | vis _ _ => rw [e] at h; simp at h
    | div => rw [e] at h; simp at h
  rw [hb0, bind_ok, hver, bind_ok] at hc
  have bytes : frame.val = b0 :: frame.val.tail := by
    cases e : frame.val with
    | nil => simp [e] at hlen
    | cons x xs =>
      rw [e] at hb0v
      simp at hb0v
      simp [hb0v]
  have vdiv : ver.val = b0.val / 16 := by rw [hverv, Nat.shiftRight_eq_div_pow]
  have fits : ¬ Slice.len frame > s.stack.link.receive_limit := by
    have : (Slice.len frame).val ≤ s.stack.link.receive_limit.val := hl
    show ¬ s.stack.link.receive_limit.val < (Slice.len frame).val
    omega
  by_cases h4 : ver = 4#u8
  · simp only [h4, ↓reduceIte] at hc
    have hc' : fastTail tmem umem s.stack s.up frame = ok (st', up') := hc
    have arr := LinkDriven.arrive_bare_v4 LKM s.stack.link hmed s.stack.last_now ⟨frame⟩ bytes
      (by rw [← vdiv, h4]; rfl) fits
    obtain ⟨H', hg', c', d', hn, o'⟩ :=
      fast_keeps m₁ m₂ ptb m₃ m₄ nh₃ nh₄ tb₂ com ko at₃ hg o ⟨frame⟩ frame arr hc'
    exact ⟨H', Grown.finish (s := ⟨st', up'⟩) hg' o', ⟨⟨_, c', shown⟩, d'⟩⟩
  by_cases h6 : ver = 6#u8
  · simp only [h6, ↓reduceIte, StackEffect.deliver_frame_slow_eq] at hc
    obtain ⟨H', hg', del, hn, hmtu, lk', ko', due⟩ :=
      deliver_frame_grown m₁ m₂ ptb m₃ m₄ nh₃ nh₄ nr₁ tb₂ com ko lk drain at₃ hg hc
    rw [hmed] at del
    exact ⟨H', Grown.finish (s := ⟨st', up'⟩) hg'
      (own_after (s' := ⟨st', up'⟩) o hn hmtu lk' ko' due), del⟩
  · simp only [h4, h6, ↓reduceIte] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
    have n4 : b0.val / 16 ≠ 4 := fun e => h4 (UScalar.eq_of_val_eq (by rw [vdiv, e]; rfl))
    have n6 : b0.val / 16 ≠ 6 := fun e => h6 (UScalar.eq_of_val_eq (by rw [vdiv, e]; rfl))
    exact dropped (LinkDriven.arrive_bare_done LKM s.stack.link hmed _ ⟨frame⟩
      (Or.inr (Or.inr ⟨b0, _, bytes, n4, n6⟩))) rfl rfl

/-- **`deliverIp` returns** from a related state, on any frame. -/
theorem deliver_ip_returns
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
    ∃ r, Stack.deliver_frame_ip (transportsUpper tmem umem) s.stack s.up frame = ok r := by
  obtain ⟨hg, -⟩ := Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  rw [StackEffect.deliver_frame_ip_eq, slice_is_empty_eq, bind_ok]
  by_cases hz : Slice.len frame = 0#usize
  · simp only [hz, decide_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hrl : fictionet_layer_link.Link.impl.receive_limit LKM s.stack.link =
      ok s.stack.link.receive_limit := rfl
  rw [hrl, bind_ok]
  by_cases hl : Slice.len frame ≤ s.stack.link.receive_limit
  swap
  · simp only [hl, ↓reduceIte]
    exact ⟨_, rfl⟩
  simp only [hl, ↓reduceIte]
  have hlen : 0 < frame.val.length := by
    have : (Slice.len frame).val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by simpa using h))
    simpa [Slice.len] using Nat.pos_of_ne_zero this
  obtain ⟨b0, hb0⟩ : ∃ b0, Slice.index_usize frame 0#usize = ok b0 := by
    have h := Slice.index_usize_spec frame 0#usize (by simpa [Slice.length] using hlen)
    cases e : Slice.index_usize frame 0#usize with
    | ret v => exact ⟨v, rfl⟩
    | vis _ _ => rw [e] at h; simp at h
    | div => rw [e] at h; simp at h
  obtain ⟨ver, hver⟩ : ∃ ver, b0 >>> 4#i32 = ok ver := by
    have h : b0 >>> 4#i32 ⦃ v => v.val = b0.val >>> 4 ⦄ := by step as ⟨v, hv, _⟩; exact hv
    cases e : b0 >>> 4#i32 with
    | ret v => exact ⟨v, rfl⟩
    | vis _ _ => rw [e] at h; simp at h
    | div => rw [e] at h; simp at h
  rw [hb0, bind_ok, hver, bind_ok]
  by_cases h4 : ver = 4#u8
  · simp only [h4, ↓reduceIte]
    exact fast_returns m₂ ptb m₃ m₄ nh₃ nh₄ tb₂ com ko at₃ hg frame
  by_cases h6 : ver = 6#u8
  · simp only [h6, ↓reduceIte, StackEffect.deliver_frame_slow_eq]
    exact deliver_frame_returns m₁ m₂ ptb m₃ m₄ nh₃ nh₄ nr₁ tb₂ com ko lk drain at₃ hg frame
  · simp only [h4, h6, ↓reduceIte]
    exact ⟨_, rfl⟩

end StackDriven
