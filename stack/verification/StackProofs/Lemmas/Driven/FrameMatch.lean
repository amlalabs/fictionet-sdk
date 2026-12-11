import StackProofs.Lemmas.Driven.FrameBody

/-! # A frame the link takes: the link's answer

* `link_held_keeps`: after the link answered `Held`, `deliver_held` keeps
  the relation, by the link's `HeldThen` clause (the packet it held goes
  through `deliver_ip_packet`; IP's refusal is the link's `held_refused`).
* `frame_body_keeps`: from the parts grown at the stack's time, the body of
  a delivery of `w` returns; the parts stay grown; `w` came to the link from
  below, taken or left, and nothing went down; the link's deadline is synced;
  what `Own` reads of the link and IP is kept. -/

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

/-- **A packet the link held.** After the link's `arrive` answered `Held`
at `T`, `deliver_held` keeps the relation. -/
theorem link_held_keeps
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ptb : PathTooBigCall ipApi)
    (m₃ : Machines.Calls.MeetsRfc tcpTakes tcpApi r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (nh₃ : NeverHeld tcpTakes Rel₃) (nh₄ : NeverHeld (udpTakes umem) Rel₄)
    (tb₂ : TakeTooBigKeeps tmem Rel₃) (com : ReleaseNoneCommutes R MB) (ko : IpKeepsOwn R MB)
    {link₁ : LinkState} {ip : (IpState R MB)} {up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    (at₃ : TcpAt tcpTakes tmem up.device_ip_mtu)
    {g₁ L : List E₁} {g₂ l₂ : List E₂} {g₃ l₃ : List E₃} {g₄ l₄ : List E₄} {T : U64}
    {h₁ : List (LinkEv fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer)}
    {h₂ : List (IpEv Q₂ A₂)} {h₃ : List (TcpEv Q₃ X₃)} {h₄ : List (UdpEv _ _)}
    (hold : HeldThen linkTakes r₁ bk₁ Rel₁ link₁ L h₁ T) (t₁ : Stamped r₁ g₁ T L)
    (i₂ : Rel₂ ip l₂ h₂) (i₃ : Rel₃ up.tcp l₃ h₃) (i₄ : Rel₄ up.udp l₄ h₄)
    (t₂ : Stamped r₂ g₂ T l₂) (t₃ : Stamped r₃ g₃ T l₃) (t₄ : Stamped r₄ g₄ T l₄) :
    ∃ link' ip' up' l₁' l₂' l₃' l₄' e₁ e₂ e₃ e₄,
      Stack.deliver_held (transportsUpper tmem umem) link₁ ip up T = ok (link', ip', up') ∧
      up'.device_ip_mtu = up.device_ip_mtu ∧
      Rel₁ link' l₁' (h₁ ++ e₁) ∧ Rel₂ ip' l₂' (h₂ ++ e₂) ∧ Rel₃ up'.tcp l₃' (h₃ ++ e₃) ∧
      Rel₄ up'.udp l₄' (h₄ ++ e₄) ∧ Stamped r₁ g₁ T l₁' ∧ Stamped r₂ g₂ T l₂' ∧
      Stamped r₃ g₃ T l₃' ∧ Stamped r₄ g₄ T l₄' ∧ LinkOwnKept link₁ link' T ∧ IpOwnKept ip ip' T ∧
      ∀ {hp H}, DJoins h₁ h₂ hp h₃ h₄ H →
        ∃ ep E, DJoins (h₁ ++ e₁) (h₂ ++ e₂) (hp ++ ep) (h₃ ++ e₃) (h₄ ++ e₄) (H ++ E) ∧
          came E = [] ∧ downs E = [] := by
  obtain ⟨⟨sd, esd, reld, i₁d, atd, ond⟩, ⟨o, hheld, hx⟩⟩ := hold
  have hheld' : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.held
      LKM link₁ = ok o := hheld
  cases o with
  | none =>
    have reld' : fictionet_layer_link.Link.Insts.Fictionet_coreLayerHoldsTuple.release LKM link₁ T none =
        ok sd := reld
    refine ⟨sd, ip, up, L ++ esd, l₂, l₃, l₄, [.released], [], [], [], ?_, rfl, i₁d,
      by simpa using i₂, by simpa using i₃, by simpa using i₄, stamped_grow t₁ atd ond, t₂, t₃, t₄,
      link_release_kept reld, IpOwnKept.refl _ _,
      fun j => ⟨[], [], by simpa using j.linkReleased, rfl, rfl⟩⟩
    rw [StackEffect.deliver_held_eq, StackEffect.take_link_held_eq, hheld']
    simp only [bind_ok, Aeneas.Std.uncurry, reld']
  | some p =>
    obtain ⟨keepx, refx⟩ := hx p rfl
    obtain ⟨o', ip', up', l₂', l₃', l₄', e₂, e₃, e₄, hd, emtu, i₂', i₃', i₄', t₂', t₃', t₄', ko', back',
      jk⟩ := ip_packet_keeps (Q₁ := fictionet_interface_packets.LinkCall)
        (A₁ := fictionet_interface_packets.LinkAnswer) m₂ ptb m₃ m₄ nh₃ nh₄ tb₂ com ko at₃ i₂ i₃ i₄
        t₂ t₃ t₄ p
    cases o' with
    | none =>
      obtain ⟨s', es', rel, i₁', at', on'⟩ := keepx
      have rel' : fictionet_layer_link.Link.Insts.Fictionet_coreLayerHoldsTuple.release LKM link₁ T
          none = ok s' := rel
      refine ⟨s', ip', up', L ++ es', l₂', l₃', l₄', [.up (.record p)], e₂, e₃, e₄, ?_, emtu, i₁',
        i₂', i₃', i₄', stamped_grow t₁ at' on', t₂', t₃', t₄', link_release_kept rel, ko',
        fun j => by simpa [linkRefusal] using jk j⟩
      rw [StackEffect.deliver_held_eq, StackEffect.take_link_held_eq, hheld']
      simp only [bind_ok, Aeneas.Std.uncurry, hd, rel']
    | some why =>
      obtain ⟨k, hk, s', es', rel, i₁', at', on'⟩ := refx why (back' why rfl)
      have hk' : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.held_refused
          LKM link₁ why = ok k := hk
      have rel' : fictionet_layer_link.Link.Insts.Fictionet_coreLayerHoldsTuple.release LKM link₁ T
          (some k) = ok s' := rel
      refine ⟨s', ip', up', L ++ es', l₂', l₃', l₄', [.up (.record p), .above (.refusal why)], e₂, e₃,
        e₄, ?_, emtu, i₁', i₂', i₃', i₄', stamped_grow t₁ at' on', t₂', t₃', t₄',
        link_release_kept rel, ko', fun j => by simpa [linkRefusal] using jk j⟩
      rw [StackEffect.deliver_held_eq, StackEffect.take_link_held_eq, hheld']
      simp only [bind_ok, Aeneas.Std.uncurry, hd, hk', rel']

/-- **The body of a delivery keeps the parts.** From the parts grown at the
stack's time, the body of a delivery of `w` returns; the parts stay grown at
that time; `w` came to the link from below (taken or left) and nothing went
down; the stack's time and the device MTU are kept, and what `Own` reads of
the link and IP; the link's deadline is synced. -/
theorem frame_body_keeps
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
    (w : Slice U8) :
    ∃ st' up' H', frameBody tmem umem st up w = ok (st', up') ∧
      Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st'.link st'.ip up'.tcp up'.udp H' ∧
      came H' = came H ++ [.record ⟨w⟩] ∧ downs H' = downs H ∧
      st'.last_now = st.last_now ∧ up'.device_ip_mtu = up.device_ip_mtu ∧
      LinkOwnKept st.link st'.link st.last_now ∧ IpOwnKept st.ip st'.ip st.last_now ∧
      st'.link_due.val = min st'.link.due.val st'.link.arp_due.val := by
  obtain ⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩ := hg
  obtain ⟨a, link₁, run, -, rest⟩ := m₁.arrive st.last_now ⟨w⟩ i₁
  have unb : ∃ up₁, upper.Transports.Insts.Fictionet_stackUpper.link_resolved tmem umem up = ok up₁ ∧
      up₁.device_ip_mtu = up.device_ip_mtu ∧ Rel₃ up₁.tcp l₃ h₃ ∧ Rel₄ up₁.udp l₄ h₄ := by
    obtain ⟨t', ht, i₃'⟩ := m₃.unblocked i₃
    obtain ⟨u', hu, i₄'⟩ := m₄.unblocked i₄
    rw [at₃.unblocked] at ht
    have hu' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        umem up.udp = ok u' := hu
    refine ⟨{ up with tcp := t', udp := u' }, ?_, rfl, i₃', i₄'⟩
    rw [StackEffect.Transports.link_resolved_eq, ht, bind_ok, hu', bind_ok]
  have mid : ∃ up1 link1 ip1 H₁, frameMatch tmem umem st up a link₁ = ok (up1, link1, ip1) ∧
      Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now link1 ip1 up1.tcp up1.udp H₁ ∧
      came H₁ = came H ++ [.record ⟨w⟩] ∧ downs H₁ = downs H ∧
      up1.device_ip_mtu = up.device_ip_mtu ∧ LinkOwnKept st.link link1 st.last_now ∧
      IpOwnKept st.ip ip1 st.last_now := by
    rcases rest with ⟨es, keep, at', on, heldThen, upRef⟩ | ⟨rfl, -, -, es, keep, at', on⟩
    · have t₁' := stamped_grow t₁ at' on
      cases a with
      | Done =>
        obtain ⟨up₁, hu, emtu, i₃', i₄'⟩ := unb
        refine ⟨up₁, link₁, st.ip, H ++ [.below ⟨w⟩], ?_, ⟨l₁ ++ es, l₂, l₃, l₄, h₁ ++ [.below ⟨w⟩],
          h₂, hp, h₃, h₄, by simpa [answer] using keep (by simp), i₂, i₃', i₄', j.taken ⟨w⟩, t₁', t₂, t₃, t₄⟩, by simp, by simp, emtu,
          lk.arrive _ _ _ _ _ run, IpOwnKept.refl _ _⟩
        simp only [frameMatch, hu, bind_ok]
      | Up p =>
        obtain ⟨o, ip', up', l₂', l₃', l₄', e₂, e₃, e₄, hd, emtu, i₂', i₃', i₄', t₂', t₃', t₄', ko',
          back', jk⟩ := ip_packet_keeps (Q₁ := fictionet_interface_packets.LinkCall)
            (A₁ := fictionet_interface_packets.LinkAnswer) m₂ ptb m₃ m₄ nh₃ nh₄ tb₂ com ko at₃ i₂ i₃
            i₄ t₂ t₃ t₄ p
        obtain ⟨ep, E, j', c, d⟩ := jk (j.taken ⟨w⟩)
        cases o with
        | none =>
          refine ⟨up', link₁, ip', H ++ [.below ⟨w⟩] ++ E, ?_, ⟨l₁ ++ es, l₂', l₃', l₄', _, _, _, _,
            _, keep (by simp), i₂', i₃', i₄', by simpa [linkRefusal, answer] using j', t₁', t₂', t₃',
            t₄'⟩, by simp [c], by simp [d], emtu, lk.arrive _ _ _ _ _ run, ko'⟩
          simp only [frameMatch, hd, bind_ok, Aeneas.Std.uncurry]
        | some why =>
          obtain ⟨link₂, es', hr, i₁', at'', on''⟩ := upRef p rfl why (back' why rfl)
          have hr' : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
              LKM link₁ st.last_now why = ok link₂ := hr
          refine ⟨up', link₂, ip', H ++ [.below ⟨w⟩] ++ E, ?_, ⟨l₁ ++ es ++ es', l₂', l₃', l₄', _, _,
            _, _, _, i₁', i₂', i₃', i₄', by simpa [linkRefusal, answer] using j',
            stamped_grow t₁' at'' on'', t₂', t₃', t₄'⟩, by simp [c], by simp [d], emtu,
            (lk.arrive _ _ _ _ _ run).trans (link_refused_kept hr), ko'⟩
          simp only [frameMatch, hd, hr', bind_ok, Aeneas.Std.uncurry]
      | Held =>
        obtain ⟨link', ip', up', l₁', l₂', l₃', l₄', e₁, e₂, e₃, e₄, hd, emtu, i₁', i₂', i₃', i₄', t₁'',
          t₂', t₃', t₄', lk', ko', jk⟩ := link_held_keeps m₂ ptb m₃ m₄ nh₃ nh₄ tb₂ com ko at₃
            (heldThen rfl) t₁' i₂ i₃ i₄ t₂ t₃ t₄
        obtain ⟨ep, E, j', c, d⟩ := jk (j.taken ⟨w⟩)
        refine ⟨up', link', ip', H ++ [.below ⟨w⟩] ++ E, ?_, ⟨l₁', l₂', l₃', l₄', _, _, _, _, _,
          by simpa using i₁', i₂', i₃', i₄', j', t₁'', t₂', t₃', t₄'⟩, by simp [c], by simp [d], emtu,
          (lk.arrive _ _ _ _ _ run).trans lk', ko'⟩
        simp only [frameMatch, hd, bind_ok, Aeneas.Std.uncurry]
      | Refused f => exact absurd run (nr₁ _ _ _ _ _ f _ i₁)
    · obtain ⟨up₁, hu, emtu, i₃', i₄'⟩ := unb
      refine ⟨up₁, link₁, st.ip, H ++ [.offered ⟨w⟩], ?_, ⟨l₁ ++ es, l₂, l₃, l₄, _, h₂, hp, h₃, h₄,
        keep, i₂, i₃', i₄', j.offered ⟨w⟩, stamped_grow t₁ at' on, t₂, t₃, t₄⟩, by simp, by simp,
        emtu, lk.arrive _ _ _ _ _ run, IpOwnKept.refl _ _⟩
      simp only [frameMatch, hu, bind_ok]
  obtain ⟨up1, link1, ip1, H₁, hm, hg₁, c₁, d₁, mtu₁, lk₁, ko₁⟩ := mid
  obtain ⟨st', H', ht, hg', c', d', n', lk', ko', due'⟩ := frame_tail_keeps drain (st := st) hg₁
  refine ⟨st', up1, H', ?_, hg', c'.trans c₁, d'.trans d₁, n', mtu₁, lk₁.trans lk', ko₁.trans ko',
    due'⟩
  have run' : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      LKM st.link st.last_now { bytes := w } = ok (a, link₁) := run
  simp only [frameBody, run', hm, ht, bind_ok, Aeneas.Std.uncurry]

end StackDriven
