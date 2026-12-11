import StackProofs.Lemmas.Driven.IpPacket
import StackProofs.Lemmas.Driven.OwnAfter

/-! # The fast paths: a frame the link would hand IP unchanged

`deliver_frame_ip` and `deliver_frame_eth` hand IP an IPv4 packet without
asking the link, where the link's `arrive` would hand IP that packet and
change nothing (bridges L5 and L4). And `deliver_frame_ip` drops what the
bare link would drop.

* `fastTail`: the fast path after the link: `deliver_ip_packet`, then the
  link's `refused` of IP's refusal (`Link::refused` changes nothing).
* `fast_keeps`: if the link's `arrive` of `w` at the stack's time would hand
  up the packet and change nothing, `fastTail` keeps the parts grown, `w`
  came to the link from below, nothing went down, and `Own` holds after.
* `drop_keeps`: if the link's `arrive` of `w` would answer `Done` and change
  nothing, the parts stay grown with `w` taken or left by the link. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

local notation "LKM" =>
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

namespace StackDriven

variable {R MB : Usize}

/-- The fast path after the link, as `deliver_frame_ip` and
`deliver_frame_eth` run it. -/
def fastTail {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) (self : (Stack R MB))
    (up0 : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD) (s : Slice U8) :
    Result ((Stack R MB) × upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD) := do
  let (o, i3, upper1) ←
    deliver_ip_packet (transportsUpper tmem umem) self.ip up0 self.last_now
      (fictionet_interface_packets.ToIp.Packet
        (fictionet_interface_packets.IpInput.Ipv4 s fictionet_interface_packets.LinkCast.Unicast))
  match o with
  | none => ok ({ self with ip := i3 }, upper1)
  | some why =>
    let l ← fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
      LKM self.link self.last_now why
    ok ({ self with link := l, ip := i3 }, upper1)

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

/-- **The fast path keeps the parts.** -/
theorem fast_keeps
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ptb : PathTooBigCall ipApi)
    (m₃ : Machines.Calls.MeetsRfc tcpTakes tcpApi r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (nh₃ : NeverHeld tcpTakes Rel₃) (nh₄ : NeverHeld (udpTakes umem) Rel₄)
    (tb₂ : TakeTooBigKeeps tmem Rel₃) (com : ReleaseNoneCommutes R MB) (ko : IpKeepsOwn R MB)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} (at₃ : TcpAt tcpTakes tmem s.up.device_ip_mtu)
    {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hg : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g s.stack.last_now s.stack.link s.stack.ip s.up.tcp
      s.up.udp H) (o : Own s) (w : Frame) (sub : Slice U8)
    (arr : linkTakes.arrive s.stack.link s.stack.last_now w =
      ok (.Up (.Packet (.Ipv4 sub .Unicast)), s.stack.link))
    {st' : (Stack R MB)} {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    (hc : fastTail tmem umem s.stack s.up sub = ok (st', up')) :
    ∃ H', Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g s.stack.last_now st'.link st'.ip up'.tcp up'.udp H' ∧
      came H' = came H ++ [.record w] ∧ downs H' = downs H ∧ st'.last_now = s.stack.last_now ∧
      Own ⟨st', up'⟩ := by
  obtain ⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩ := hg
  obtain ⟨a, link₁, run, -, rest⟩ := m₁.arrive s.stack.last_now w i₁
  rw [arr] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rcases rest with ⟨es, keep, at', on, -, upRef⟩ | ⟨h, -⟩
  swap
  · cases h
  have t₁' := stamped_grow t₁ at' on
  obtain ⟨oo, ip', up₁, l₂', l₃', l₄', e₂, e₃, e₄, hd, emtu, i₂', i₃', i₄', t₂', t₃', t₄', ko', back',
    jk⟩ := ip_packet_keeps (Q₁ := fictionet_interface_packets.LinkCall)
      (A₁ := fictionet_interface_packets.LinkAnswer) m₂ ptb m₃ m₄ nh₃ nh₄ tb₂ com ko at₃ i₂ i₃ i₄ t₂
      t₃ t₄ (.Packet (.Ipv4 sub .Unicast))
  obtain ⟨ep, E, j', c, d⟩ := jk (j.taken w)
  have own : ∀ link' : LinkState, link' = s.stack.link →
      Own ⟨{ s.stack with link := link', ip := ip' }, up₁⟩ := by
    intro link' hl
    subst hl
    exact own_after (s' := ⟨{ s.stack with ip := ip' }, up₁⟩) o rfl emtu
      (LinkOwnKept.refl _ _) ko' o.link_due
  cases oo with
  | none =>
    simp only [fastTail, hd, bind_ok, Aeneas.Std.uncurry] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
    exact ⟨H ++ [.below w] ++ E, ⟨l₁ ++ es, l₂', l₃', l₄', _, _, _, _, _, keep (by simp), i₂', i₃',
      i₄', by simpa [linkRefusal, answer] using j', t₁', t₂', t₃', t₄'⟩, by simp [c], by simp [d], rfl,
      own _ rfl⟩
  | some why =>
    obtain ⟨link₂, es', hr, i₁', at'', on''⟩ := upRef _ rfl why (back' why rfl)
    have same := link_refused_same hr
    subst same
    have hr' : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
        LKM s.stack.link s.stack.last_now why = ok s.stack.link := hr
    simp only [fastTail, hd, hr', bind_ok, Aeneas.Std.uncurry] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
    exact ⟨H ++ [.below w] ++ E, ⟨l₁ ++ es ++ es', l₂', l₃', l₄', _, _, _, _, _, i₁', i₂', i₃', i₄',
      by simpa [linkRefusal, answer] using j', stamped_grow t₁' at'' on'', t₂', t₃', t₄'⟩,
      by simp [c], by simp [d], rfl, own _ rfl⟩

/-- **A frame the link drops.** If the link's `arrive` of `w` at the stack's
time answers `Done` and changes nothing, the parts stay grown, the link's
log grown by its taking or leaving `w`. -/
theorem drop_keeps
    (m₁ : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    {st : (Stack R MB)} {up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hg : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip up.tcp up.udp H)
    (w : Frame) (arr : linkTakes.arrive st.link st.last_now w = ok (.Done, st.link)) :
    ∃ H', Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip up.tcp up.udp H' ∧
      came H' = came H ++ [.record w] ∧ downs H' = downs H := by
  obtain ⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩ := hg
  obtain ⟨a, link₁, run, -, rest⟩ := m₁.arrive st.last_now w i₁
  rw [arr] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rcases rest with ⟨es, keep, at', on, -, -⟩ | ⟨-, -, -, es, keep, at', on⟩
  · exact ⟨H ++ [.below w], ⟨l₁ ++ es, l₂, l₃, l₄, h₁ ++ [.below w], h₂, hp, h₃, h₄,
      by simpa [answer] using keep (by simp), i₂, i₃, i₄, j.taken w, stamped_grow t₁ at' on, t₂, t₃,
      t₄⟩, by simp, by simp⟩
  · exact ⟨H ++ [.offered w], ⟨l₁ ++ es, l₂, l₃, l₄, h₁ ++ [.offered w], h₂, hp, h₃, h₄, keep, i₂,
      i₃, i₄, j.offered w, stamped_grow t₁ at' on, t₂, t₃, t₄⟩, by simp, by simp⟩

/-- **The fast path returns** from the parts grown at the stack's time. -/
theorem fast_returns
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ptb : PathTooBigCall ipApi)
    (m₃ : Machines.Calls.MeetsRfc tcpTakes tcpApi r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (nh₃ : NeverHeld tcpTakes Rel₃) (nh₄ : NeverHeld (udpTakes umem) Rel₄)
    (tb₂ : TakeTooBigKeeps tmem Rel₃) (com : ReleaseNoneCommutes R MB) (ko : IpKeepsOwn R MB)
    {st : (Stack R MB)} {up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    (at₃ : TcpAt tcpTakes tmem up.device_ip_mtu) {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hg : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip up.tcp up.udp H)
    (sub : Slice U8) : ∃ r, fastTail tmem umem st up sub = ok r := by
  obtain ⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, -, i₂, i₃, i₄, -, -, t₂, t₃, t₄⟩ := hg
  obtain ⟨oo, ip', up₁, -, -, -, -, -, -, hd, -⟩ := ip_packet_keeps
    (Q₁ := fictionet_interface_packets.LinkCall) (A₁ := fictionet_interface_packets.LinkAnswer)
    m₂ ptb m₃ m₄ nh₃ nh₄ tb₂ com ko at₃ i₂ i₃ i₄ t₂ t₃ t₄ (.Packet (.Ipv4 sub .Unicast))
  cases oo with
  | none => exact ⟨({ st with ip := ip' }, up₁), by simp only [fastTail, hd, bind_ok, Aeneas.Std.uncurry]⟩
  | some why =>
    have hr' : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
        LKM st.link st.last_now why = ok st.link := rfl
    exact ⟨({ st with ip := ip' }, up₁), by simp only [fastTail, hd, hr', bind_ok, Aeneas.Std.uncurry]⟩

end StackDriven
