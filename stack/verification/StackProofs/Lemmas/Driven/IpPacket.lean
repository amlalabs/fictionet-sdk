import StackProofs.Lemmas.Driven.UpperArrive
import StackProofs.Lemmas.Driven.ErrorTaken
import StackProofs.Effect.Ingress.DeliverIpPacket
import StackProofs.Effect.Ingress.DeliverIpHeld
import StackProofs.Effect.Ingress.IsError
import StackProofs.Lemmas.StackMemory

/-! # A packet the link hands IP: `deliver_ip_packet`

`deliver_ip_packet` gives IP a packet at the stack's time `T` and hands
what IP hands up to the upper, `Transports`: a record to the transport its
number names (a refusal back to IP, `Ip::refused`; an ICMP error taken,
`error_taken`); a reassembled datagram IP held through `deliver_ip_held`
(`held`, the upper, `held_refused`, `error_taken`, `release`). It answers
IP's refusal of the packet, if any, for the link to take.

* `ip_held_keeps`: after IP answered `Held`, `deliver_ip_held` keeps the
  relation, by IP's `HeldThen` clause; `error_taken` runs before `release`
  natively and after it in IP's log (`ReleaseNoneCommutes`).
* `ip_packet_keeps`: from IP and the transports related at logs stamped at
  `T`, `deliver_ip_packet` returns; each stays related at a log stamped at
  `T`; and the link's handing the packet up (then taking IP's refusal) joins
  what IP and the transports did. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

/-- **IP's `release` of no refusal and its `path_too_big` commute**: the
first ends the reassembly IP held (`Reasm::release`), the second lowers a
path in the host (`Host::tick`, `lower_path`, `too_big6`)
(`layers/ip/src/lib.rs`, `Ip::path_too_big` and `Holds::release`). -/
def ReleaseNoneCommutes (R MB : Usize) : Prop :=
  ∀ (ip : (IpState R MB)) (now : U64) (t : fictionet_interface_datagrams.TooBig),
    (do let i ← fictionet_layer_ip.Ip.path_too_big (StackEffect.stackMem R MB) ip now t
        (ipTakes R MB).HoldsInst.release i now none) =
      (do let i ← (ipTakes R MB).HoldsInst.release ip now none
          fictionet_layer_ip.Ip.path_too_big (StackEffect.stackMem R MB) i now t)

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
  {E₂ E₃ E₄ Q₁ A₁ Q₂ A₂ Q₃ X₃ : Type}
  {B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}
  {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
  {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD}

/-- `error_taken` on IP before `release` of no refusal is `release`, then
`error_taken`, given the second returns. -/
theorem error_then_release (com : ReleaseNoneCommutes R MB)
    {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
    (tb₂ : TakeTooBigKeeps tmem Rel₃) {up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    {l₃ : List E₃} {h₃ : List (TcpEv Q₃ X₃)} (i₃ : Rel₃ up.tcp l₃ h₃)
    {ip₁ s' ip' : (IpState R MB)} {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} {T : U64}
    (rel : (ipTakes R MB).HoldsInst.release ip₁ T none = ok s')
    (err : error_taken (transportsUpper tmem umem) s' up T = ok (ip', up')) :
    ∃ ip₂, error_taken (transportsUpper tmem umem) ip₁ up T = ok (ip₂, up') ∧
      (ipTakes R MB).HoldsInst.release ip₂ T none = ok ip' := by
  obtain ⟨o, up₁, tbr, -, -, -⟩ := too_big_taken_keeps (umem := umem) tb₂ i₃
  cases o with
  | none =>
    rw [StackEffect.error_taken_none _ s' up up₁ T tbr] at err
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective err)
    exact ⟨ip₁, StackEffect.error_taken_none _ ip₁ up up₁ T tbr, rel⟩
  | some t =>
    have e := com ip₁ T t
    unfold error_taken at err
    have tbr' : upper.Transports.Insts.Fictionet_stackUpper.too_big_taken tmem umem up =
        ok (some t, up₁) := tbr
    simp only [tbr', bind_ok] at err
    obtain ⟨ip'', hp, hk⟩ := bind_ok_inv err
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
    rw [rel, bind_ok, hp] at e
    obtain ⟨ip₂, hp₂, hr₂⟩ := bind_ok_inv e
    exact ⟨ip₂, StackEffect.error_taken_some _ ip₁ ip₂ up up₁ T t tbr hp₂, hr₂⟩

variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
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
  {b₂ b₃ b₄ : Nat} {bk₁ : fictionet_interface_packets.Taken → ToIp → Prop}
  {bk₂ : Unreachable → IpUp → Prop}
  {u₃ : fictionet_interface_streams.tcp.TcpError → TcpUp → Prop}
  {u₄ : fictionet_interface_datagrams_with_ports.RecvError → UdpUp → Prop}
  {sz₁ : LinkReq → Nat → Prop} {sz₂ : IpReq → Nat → Prop}
  {sz₃ sz₄ : fictionet_core.layer.NoUnit → Nat → Prop}
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
    List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop}

/-- **A datagram IP held.** After IP's `arrive` answered `Held` at `T`,
`deliver_ip_held` keeps the relation: IP's `HeldThen` clause gives the
record held, handed to the upper and refused or taken, or none; `release`
ends it, `error_taken` tells IP a path the upper took. -/
theorem ip_held_keeps
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ptb : PathTooBigCall ipApi)
    (m₃ : Machines.Calls.MeetsRfc tcpTakes tcpApi r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (nh₃ : NeverHeld tcpTakes Rel₃) (nh₄ : NeverHeld (udpTakes umem) Rel₄)
    (tb₂ : TakeTooBigKeeps tmem Rel₃) (com : ReleaseNoneCommutes R MB) (ko : IpKeepsOwn R MB)
    {ip₁ : (IpState R MB)} {up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    (at₃ : TcpAt tcpTakes tmem up.device_ip_mtu)
    {g₂ L : List E₂} {g₃ l₃ : List E₃} {g₄ l₄ : List E₄} {T : U64} {h₂ : List (IpEv Q₂ A₂)}
    {h₃ : List (TcpEv Q₃ X₃)} {h₄ : List (UdpEv _ _)}
    (hold : HeldThen (ipTakes R MB) r₂ (pairBack bk₂) Rel₂ ip₁ L h₂ T) (t₂ : Stamped r₂ g₂ T L)
    (i₃ : Rel₃ up.tcp l₃ h₃) (i₄ : Rel₄ up.udp l₄ h₄) (t₃ : Stamped r₃ g₃ T l₃)
    (t₄ : Stamped r₄ g₄ T l₄) :
    ∃ ip' up' l₂' l₃' l₄' e₂ e₃ e₄,
      deliver_ip_held (transportsUpper tmem umem) ip₁ up T = ok (ip', up') ∧
      up'.device_ip_mtu = up.device_ip_mtu ∧
      Rel₂ ip' l₂' (h₂ ++ e₂) ∧ Rel₃ up'.tcp l₃' (h₃ ++ e₃) ∧ Rel₄ up'.udp l₄' (h₄ ++ e₄) ∧
      Stamped r₂ g₂ T l₂' ∧ Stamped r₃ g₃ T l₃' ∧ Stamped r₄ g₄ T l₄' ∧ IpOwnKept ip₁ ip' T ∧
      ∀ {h₁ : List (LinkEv Q₁ A₁)} {hp H}, DJoins h₁ h₂ hp h₃ h₄ H →
        ∃ ep E, DJoins h₁ (h₂ ++ e₂) (hp ++ ep) (h₃ ++ e₃) (h₄ ++ e₄) (H ++ E) ∧
          came E = [] ∧ downs E = [] := by
  obtain ⟨⟨sd, esd, reld, i₂d, atd, ond⟩, ⟨o, hheld, hx⟩⟩ := hold
  have hheld' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
      (StackEffect.stackMem R MB) ip₁ = ok o := hheld
  cases o with
  | none =>
    obtain ⟨ip', up', l₂', e₂, errk, emtu, eudp, i₃', i₂', t₂', -, jk⟩ :=
      error_taken_keeps (umem := umem) m₂ ptb ko tb₂ i₂d (stamped_grow t₂ atd ond) i₃
    obtain ⟨ip₂, err₁, rel₁⟩ := error_then_release com tb₂ i₃ reld errk
    have rel₁' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release (StackEffect.stackMem R MB) ip₂ T none =
        ok ip' := rel₁
    refine ⟨ip', up', l₂', l₃, l₄, [.released] ++ e₂, [], [], ?_, emtu, by simpa using i₂',
      by simpa using i₃', by rw [eudp]; simpa using i₄, t₂', t₃, t₄,
      (error_taken_own ko err₁).trans (ko.release _ _ _ _ rel₁), fun j => ⟨[], [], by simpa using jk j.ipReleased, rfl, rfl⟩⟩
    rw [StackEffect.deliver_ip_held_eq, hheld', bind_ok]
    simp only [bind_ok, Aeneas.Std.uncurry, core.option.Option.is_none, Option.isNone_none,
          ↓reduceIte, err₁, rel₁']
  | some x =>
    obtain ⟨keepx, refx⟩ := hx x rfl
    obtain ⟨ou, up₁, l₃', l₄', e₃, e₄, harr, emtu, i₃', i₄', t₃', t₄', back, jk⟩ :=
      upper_arrive_keeps (Q₁ := Q₁) (Q₂ := Q₂) (A₁ := A₁) (A₂ := A₂) m₃ m₄ nh₃ nh₄ at₃ i₃ i₄ t₃ t₄ x
    have harr' := (transportsUpper_arrive (tmem := tmem) (umem := umem) up T x).symm.trans harr
    cases ou with
    | some w =>
      obtain ⟨k, hk, s', es', relk, i₂', at', on'⟩ := refx w (back w rfl)
      have hk' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_refused
          (StackEffect.stackMem R MB) ip₁ w = ok k := hk
      have relk' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release (StackEffect.stackMem R MB) ip₁ T
          (some k) = ok s' := relk
      refine ⟨s', up₁, L ++ es', l₃', l₄', [.up (.record x), .above (.refusal w)], e₃, e₄, ?_, emtu,
        by simpa using i₂', i₃', i₄', stamped_grow t₂ at' on', t₃', t₄', ko.release _ _ _ _ relk,
        fun j => by simpa [refusalAbove] using jk j⟩
      rw [StackEffect.deliver_ip_held_eq, hheld', bind_ok]
      simp only [bind_ok, Aeneas.Std.uncurry, harr', hk', core.option.Option.is_none, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte, relk']
    | none =>
      obtain ⟨s', es', relk, i₂k, at', on'⟩ := keepx
      obtain ⟨ip', up', l₂', e₂, errk, emtu', eudp, i₃'', i₂', t₂', -, jk2⟩ :=
        error_taken_keeps (umem := umem) m₂ ptb ko tb₂ i₂k (stamped_grow t₂ at' on') i₃'
      obtain ⟨ip₂, err₁, rel₁⟩ := error_then_release com tb₂ i₃' relk errk
      have rel₁' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release (StackEffect.stackMem R MB) ip₂ T
          none = ok ip' := rel₁
      refine ⟨ip', up', l₂', l₃', l₄', [.up (.record x)] ++ e₂, e₃, e₄, ?_, emtu'.trans emtu,
        by simpa using i₂', i₃'', by rw [eudp]; exact i₄', t₂', t₃', t₄',
        (error_taken_own ko err₁).trans (ko.release _ _ _ _ rel₁), fun j => ?_⟩
      · rw [StackEffect.deliver_ip_held_eq, hheld', bind_ok]
        simp only [bind_ok, Aeneas.Std.uncurry, harr', core.option.Option.is_none, Option.isNone_none,
          ↓reduceIte, err₁,
          rel₁']
      · obtain ⟨ep, E, j', c, d⟩ := jk j
        exact ⟨ep, E, by simpa [refusalAbove] using jk2 j', c, d⟩

/-- What the link takes from above after handing a packet up: IP's refusal,
if IP refused it. -/
def linkRefusal : Option fictionet_interface_packets.Taken → List (LinkEv Q₁ A₁)
  | none => []
  | some w => [.above (.refusal w)]

/-- **A packet IP takes.** From IP and the transports related at logs
stamped at `T`, `deliver_ip_packet` of `p` at `T` returns `o`; each stays
related at a log stamped at `T`, what crossed its sides grown; the device
MTU is kept; `o` is IP's refusal of `p`, holding it; and the link's handing
`p` up, then taking the refusal, joins what IP and the transports did. -/
theorem ip_packet_keeps
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ptb : PathTooBigCall ipApi)
    (m₃ : Machines.Calls.MeetsRfc tcpTakes tcpApi r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (nh₃ : NeverHeld tcpTakes Rel₃) (nh₄ : NeverHeld (udpTakes umem) Rel₄)
    (tb₂ : TakeTooBigKeeps tmem Rel₃) (com : ReleaseNoneCommutes R MB) (ko : IpKeepsOwn R MB)
    {ip : (IpState R MB)} {up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    (at₃ : TcpAt tcpTakes tmem up.device_ip_mtu)
    {g₂ l₂ : List E₂} {g₃ l₃ : List E₃} {g₄ l₄ : List E₄} {T : U64} {h₂ : List (IpEv Q₂ A₂)}
    {h₃ : List (TcpEv Q₃ X₃)} {h₄ : List (UdpEv _ _)}
    (i₂ : Rel₂ ip l₂ h₂) (i₃ : Rel₃ up.tcp l₃ h₃) (i₄ : Rel₄ up.udp l₄ h₄)
    (t₂ : Stamped r₂ g₂ T l₂) (t₃ : Stamped r₃ g₃ T l₃) (t₄ : Stamped r₄ g₄ T l₄) (p : ToIp) :
    ∃ o ip' up' l₂' l₃' l₄' e₂ e₃ e₄,
      deliver_ip_packet (transportsUpper tmem umem) ip up T p = ok (o, ip', up') ∧
      up'.device_ip_mtu = up.device_ip_mtu ∧
      Rel₂ ip' l₂' (h₂ ++ e₂) ∧ Rel₃ up'.tcp l₃' (h₃ ++ e₃) ∧ Rel₄ up'.udp l₄' (h₄ ++ e₄) ∧
      Stamped r₂ g₂ T l₂' ∧ Stamped r₃ g₃ T l₃' ∧ Stamped r₄ g₄ T l₄' ∧ IpOwnKept ip ip' T ∧
      (∀ w, o = some w → bk₁ w p) ∧
      ∀ {h₁ : List (LinkEv Q₁ A₁)} {hp H}, DJoins h₁ h₂ hp h₃ h₄ H →
        ∃ ep E, DJoins (h₁ ++ [.up (.record p)] ++ linkRefusal o) (h₂ ++ e₂) (hp ++ ep) (h₃ ++ e₃)
          (h₄ ++ e₄) (H ++ E) ∧ came E = [] ∧ downs E = [] := by
  obtain ⟨a, ip₁, run, hands, rest⟩ := m₂.arrive T p i₂
  have run' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      (StackEffect.stackMem R MB) ip T p = ok (a, ip₁) := run
  rcases rest with ⟨es, keep, at', on, heldThen, upRef⟩ | ⟨rfl, -, -, es, keep, at', on⟩
  · have t₂' := stamped_grow t₂ at' on
    cases a with
    | Done =>
      refine ⟨none, ip₁, up, l₂ ++ es, l₃, l₄, [.below p], [], [], ?_, rfl, keep (by simp),
        by simpa using i₃, by simpa using i₄, t₂', t₃, t₄, ko.arrive _ _ _ _ _ run,
        (fun w hw => by cases hw),
        fun j => ⟨[], [], by simpa [linkRefusal] using j.linkUp p, rfl, rfl⟩⟩
      rw [StackEffect.deliver_ip_packet_eq, run']
      simp only [bind_ok, Aeneas.Std.uncurry]
    | Refused w =>
      refine ⟨some w, ip₁, up, l₂ ++ es, l₃, l₄, [.below p, .down (.refusal w)], [], [], ?_, rfl,
        keep (by simp), by simpa using i₃, by simpa using i₄, t₂', t₃, t₄, ko.arrive _ _ _ _ _ run,
        (fun w' hw => by cases hw; exact hands),
        fun j => ⟨[], [], by simpa [linkRefusal, Item.asked] using (j.linkUp p).ipDown (.refusal w),
          rfl, rfl⟩⟩
      rw [StackEffect.deliver_ip_packet_eq, run']
      simp only [bind_ok, Aeneas.Std.uncurry]
    | Held =>
      obtain ⟨ip', up', l₂', l₃', l₄', e₂, e₃, e₄, hd, emtu, i₂', i₃', i₄', t₂'', t₃', t₄', ko', jk⟩ :=
        ip_held_keeps (Q₁ := Q₁) (A₁ := A₁) m₂ ptb m₃ m₄ nh₃ nh₄ tb₂ com ko at₃ (heldThen rfl) t₂'
          i₃ i₄ t₃ t₄
      refine ⟨none, ip', up', l₂', l₃', l₄', [.below p] ++ e₂, e₃, e₄, ?_, emtu, by simpa using i₂',
        i₃', i₄', t₂'', t₃', t₄', (ko.arrive _ _ _ _ _ run).trans ko', (fun w hw => by cases hw),
        fun j => ?_⟩
      · rw [StackEffect.deliver_ip_packet_eq, run']
        simp only [bind_ok, Aeneas.Std.uncurry, hd]
      · obtain ⟨ep, E, j', c, d⟩ := jk (j.linkUp p)
        exact ⟨ep, E, by simpa [linkRefusal] using j', c, d⟩
    | Up y =>
      have i₂₁ := keep (by simp)
      obtain ⟨ou, up₁, l₃', l₄', e₃, e₄, harr, emtu, i₃', i₄', t₃', t₄', back, jk⟩ :=
        upper_arrive_keeps (Q₁ := Q₁) (Q₂ := Q₂) (A₁ := A₁) (A₂ := A₂) m₃ m₄ nh₃ nh₄ at₃ i₃ i₄ t₃ t₄ y
      have harr' := (transportsUpper_arrive (tmem := tmem) (umem := umem) up T y).symm.trans harr
      obtain ⟨err, herr⟩ : ∃ b, fictionet_stack.is_error y = ok b := ⟨_, StackEffect.is_error_eq y⟩
      cases ou with
      | some w =>
        obtain ⟨ip₂, es', hr, i₂', at'', on''⟩ := upRef y rfl w (back w rfl)
        have hr' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
            (StackEffect.stackMem R MB) ip₁ T w = ok ip₂ := hr
        refine ⟨none, ip₂, up₁, l₂ ++ es ++ es', l₃', l₄',
          [.below p, .up (.record y), .above (.refusal w)], e₃, e₄, ?_, emtu,
          by simpa [answer] using i₂', i₃', i₄', stamped_grow t₂' at'' on'', t₃', t₄',
          (ko.arrive _ _ _ _ _ run).trans (ko.refused _ _ _ _ hr), (fun w hw => by cases hw),
          fun j => ?_⟩
        · rw [StackEffect.deliver_ip_packet_eq, run']
          simp only [bind_ok, Aeneas.Std.uncurry, herr, harr', hr']
        · obtain ⟨ep, E, j', c, d⟩ := jk (j.linkUp p)
          exact ⟨ep, E, by simpa [linkRefusal, refusalAbove] using j', c, d⟩
      | none =>
        cases err with
        | false =>
          refine ⟨none, ip₁, up₁, l₂ ++ es, l₃', l₄', [.below p, .up (.record y)], e₃, e₄, ?_, emtu,
            by simpa [answer] using i₂₁, i₃', i₄', t₂', t₃', t₄', ko.arrive _ _ _ _ _ run,
            (fun w hw => by cases hw), fun j => ?_⟩
          · rw [StackEffect.deliver_ip_packet_eq, run']
            simp only [bind_ok, Aeneas.Std.uncurry, herr, harr', Bool.false_eq_true, ↓reduceIte]
          · obtain ⟨ep, E, j', c, d⟩ := jk (j.linkUp p)
            exact ⟨ep, E, by simpa [linkRefusal, refusalAbove] using j', c, d⟩
        | true =>
          obtain ⟨ip₂, up₂, l₂', e₂, errk, emtu', eudp, i₃'', i₂', t₂'', ko₂, jk2⟩ :=
            error_taken_keeps (umem := umem) m₂ ptb ko tb₂ i₂₁ t₂' i₃'
          refine ⟨none, ip₂, up₂, l₂', l₃', l₄', [.below p, .up (.record y)] ++ e₂, e₃, e₄, ?_,
            emtu'.trans emtu, by simpa [answer] using i₂', i₃'', by rw [eudp]; exact i₄', t₂'', t₃',
            t₄', (ko.arrive _ _ _ _ _ run).trans ko₂, (fun w hw => by cases hw), fun j => ?_⟩
          · rw [StackEffect.deliver_ip_packet_eq, run']
            simp only [bind_ok, Aeneas.Std.uncurry, herr, harr', ↓reduceIte, errk]
          · obtain ⟨ep, E, j', c, d⟩ := jk (j.linkUp p)
            exact ⟨ep, E, by simpa [linkRefusal, refusalAbove] using jk2 j', c, d⟩
  · refine ⟨none, ip₁, up, l₂ ++ es, l₃, l₄, [.offered p], [], [], ?_, rfl, keep,
      by simpa using i₃, by simpa using i₄, stamped_grow t₂ at' on, t₃, t₄, ko.arrive _ _ _ _ _ run,
      (fun w hw => by cases hw),
      fun j => ⟨[], [], by simpa [linkRefusal] using j.linkUpOffered p, rfl, rfl⟩⟩
    rw [StackEffect.deliver_ip_packet_eq, run']
    simp only [bind_ok, Aeneas.Std.uncurry]

end StackDriven
