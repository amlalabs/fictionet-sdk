import StackProofs.Lemmas.Driven.IpPacket
import StackProofs.Effect.Ingress.DeliverHeld
import StackProofs.Effect.Ingress.TakeLinkHeld
import StackProofs.Effect.Ingress.DeliverShortEth
import StackProofs.Effect.Ingress.DeliverFrame
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Transports.LinkResolved

/-! # A frame the link takes: the body of `deliver_frame`

`Stack::deliver_frame` (and `deliver_short_eth` after padding) gives the link
a frame at the stack's time `T` and, by the link's answer, hands its packet
to IP and the upper (`deliver_ip_packet`), lets the upper retry after the
link resolved a neighbour (`link_resolved`), or delivers the packet the link
held (`deliver_held`); then it drains the link's notices to IP
(`drain_link_up`, if any) and syncs the stack's link deadline.

* `frameBody`: that body, as the translation states it (`frameBody_short`,
  `frameBody_frame`: it is `deliver_short_eth`'s and `deliver_frame`'s).
* `DrainLinkUpKeeps`: `drain_link_up` keeps the parts grown, crossing no
  outer side, and what `Own` reads of the link and IP (unit D-S1's step).
* `frame_body_keeps`: from the parts grown at `T`, the body returns; the
  parts stay grown at `T`; the frame came to the link from below (taken or
  left) and nothing went down; the link's deadline is synced. -/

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

section Defs
variable (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
  (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)

/-- What the body does with the link's answer `a`, the link after it `link`. -/
def frameMatch (self : (Stack R MB)) (up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD)
    (a : fictionet_core.layer.Arrival ToIp Device) (link : LinkState) :
    Result (upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD × LinkState × (IpState R MB)) :=
  match a with
  | .Done => do
    let upper2 ← (transportsUpper tmem umem).link_resolved up
    ok (upper2, link, self.ip)
  | .Up packet => do
    let (o, ip1, upper2) ← deliver_ip_packet (transportsUpper tmem umem) self.ip up self.last_now packet
    let l ← match o with
      | none => ok link
      | some why => linkTakes.refused link self.last_now why
    ok (upper2, l, ip1)
  | .Held => do
    let (link2, ip1, upper2) ←
      Stack.deliver_held (transportsUpper tmem umem) link self.ip up self.last_now
    ok (upper2, link2, ip1)
  | .Refused _ => ok (up, link, self.ip)

/-- The body's end: drain the link's notices if any, sync the deadline. -/
def frameTail (self : (Stack R MB)) (link1 : LinkState) (ip : (IpState R MB))
    (up1 : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD) :
    Result ((Stack R MB) × upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD) := do
  let self1 ←
    if link1.owed_up_len > 0#usize then Stack.drain_link_up { self with link := link1, ip }
    else ok { self with link := link1, ip }
  let self2 ← Stack.sync_link_due self1
  ok (self2, up1)

/-- **The body of a delivery** of the octets `s` to the link. -/
def frameBody (self : (Stack R MB)) (up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD) (s : Slice U8) :
    Result ((Stack R MB) × upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD) := do
  let (a, link) ← linkTakes.arrive self.link self.last_now { bytes := s }
  let (up1, link1, ip) ← frameMatch tmem umem self up a link
  frameTail self link1 ip up1

end Defs

variable {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
  {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD}

theorem frameBody_short (self : (Stack R MB)) (up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD)
    (frame : Slice U8) :
    Stack.deliver_short_eth (transportsUpper tmem umem) self up frame = (do
      let padded1 ← Stack.deliver_short_eth_loop frame (Array.repeat 60#usize 0#u8) 0#usize
      let s ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice U8)) padded1 ()
      frameBody tmem umem self up s) := by
  rw [StackEffect.deliver_short_eth_eq]
  rfl

theorem link_with_medium (s : LinkState) : { s with medium := s.medium } = s := rfl

/-- **`drain_link_up` keeps the parts** (unit D-S1's `drain_link_up` step):
from the parts grown at the stack's time, it returns, keeps them grown at
that time, crosses no outer side, keeps the stack's time and what `Own`
reads of the link and IP. -/
def DrainLinkUpKeeps (r₁ : Rfc E₁ B₁ U₁ W₁ D₁) (r₂ : Rfc E₂ B₂ U₂ W₂ D₂) (r₃ : Rfc E₃ B₃ U₃ W₃ D₃)
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄)
    (Rel₁ : LinkState → List E₁ →
      List (LinkEv fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer) → Prop)
    (Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop)
    (Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop)
    (Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
      List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
        (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
          fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop) : Prop :=
  ∀ (st : (Stack R MB)) (tcp : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (udp : fictionet_layer_udp.Udp UX UM UP UR UAD) (g : List (Part E₁ E₂ E₃ E₄)) H,
    Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st.link st.ip tcp udp H →
    ∃ st' H', Stack.drain_link_up st = ok st' ∧
      Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st'.link st'.ip tcp udp H' ∧
      came H' = came H ∧ downs H' = downs H ∧ st'.last_now = st.last_now ∧
      LinkOwnKept st.link st'.link st.last_now ∧ IpOwnKept st.ip st'.ip st.last_now

variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {Rel₁ : LinkState → List E₁ →
    List (LinkEv fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer) → Prop}
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
    List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop}

/-- **The body's end keeps the parts.** -/
theorem frame_tail_keeps (drain : DrainLinkUpKeeps r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄)
    {st : (Stack R MB)} {link1 : LinkState} {ip1 : (IpState R MB)}
    {up1 : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hg : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now link1 ip1 up1.tcp up1.udp H) :
    ∃ st' H', frameTail st link1 ip1 up1 = ok (st', up1) ∧
      Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g st.last_now st'.link st'.ip up1.tcp up1.udp H' ∧
      came H' = came H ∧ downs H' = downs H ∧ st'.last_now = st.last_now ∧
      LinkOwnKept link1 st'.link st.last_now ∧ IpOwnKept ip1 st'.ip st.last_now ∧
      st'.link_due.val = min st'.link.due.val st'.link.arp_due.val := by
  have sync : ∀ st₁ : (Stack R MB), ∃ st₂, Stack.sync_link_due st₁ = ok st₂ ∧ st₂.link = st₁.link ∧
      st₂.ip = st₁.ip ∧ st₂.last_now = st₁.last_now ∧
      st₂.link_due.val = min st₂.link.due.val st₂.link.arp_due.val := by
    intro st₁
    rw [StackEffect.sync_link_due_eq]
    by_cases hlt : st₁.link.due < st₁.link.arp_due
    · refine ⟨{ st₁ with link_due := st₁.link.due }, by simp only [hlt, ↓reduceIte], rfl, rfl, rfl, ?_⟩
      have : st₁.link.due.val < st₁.link.arp_due.val := hlt
      simp only
      omega
    · refine ⟨{ st₁ with link_due := st₁.link.arp_due }, by simp only [hlt, ↓reduceIte], rfl, rfl,
        rfl, ?_⟩
      have : ¬ st₁.link.due.val < st₁.link.arp_due.val := hlt
      simp only
      omega
  by_cases hd : link1.owed_up_len > 0#usize
  · obtain ⟨st₁, H', dr, hg', ec, ed, el, kl, ki⟩ := drain { st with link := link1, ip := ip1 }
      up1.tcp up1.udp g H hg
    obtain ⟨st₂, sy, sl, si, sn, sd⟩ := sync st₁
    refine ⟨st₂, H', ?_, by rw [sl, si]; exact hg', ec, ed, sn.trans el,
      by rw [sl]; exact kl, by rw [si]; exact ki, sd⟩
    simp only [frameTail, hd, ↓reduceIte, dr, sy, bind_ok]
  · obtain ⟨st₂, sy, sl, si, sn, sd⟩ := sync { st with link := link1, ip := ip1 }
    refine ⟨st₂, H, ?_, by rw [sl, si]; exact hg, rfl, rfl, sn, by rw [sl]; exact LinkOwnKept.refl _ _,
      by rw [si]; exact IpOwnKept.refl _ _, sd⟩
    simp only [frameTail, hd, ↓reduceIte, sy, bind_ok]

end StackDriven
