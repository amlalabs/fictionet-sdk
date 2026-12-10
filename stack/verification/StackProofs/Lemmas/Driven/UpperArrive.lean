import StackProofs.Lemmas.Driven.Hyps
import StackProofs.Lemmas.Driven.Up
import StackProofs.Lemmas.Driven.Down
import StackProofs.Effect.Ingress.TransportsArrive
import DatagramsInterface.Effect.TooBig

/-! # `Transports::arrive`: a record IP hands up

`Transports::arrive` hands a record IP handed up to the transport its
protocol number names: TCP (at the device's IP MTU), UDP, or neither, which
refuses it with `Neither`. `upper_arrive_keeps`: from the transports related
at logs stamped at `T`, the call at `T` returns; each transport's relation
is kept, its log grown by its arrival clause's events; and IP's handing up
of the record (and taking of the refusal, if any) joins the transports'
taking of it, whatever IP's and the link's logs were. A refusal holds the
record (`pairBack`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
  {E₃ E₄ Q₁ A₁ Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
  {B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}

/-- What IP takes from above after handing a record up: the refusal, if
the record was refused. -/
def refusalAbove : Option (fictionet_core.layer.PairRefusal IpUp Unreachable) → List (IpEv Q₂ A₂)
  | none => []
  | some w => [.above (.refusal w)]

/-- The refusal `Transports::arrive` answers for a transport's arrival. -/
def pairRefusalOf {Ab : Type} :
    fictionet_core.layer.Arrival Ab Unreachable → Option (fictionet_core.layer.PairRefusal IpUp Unreachable)
  | .Refused pu => some (.Refused pu)
  | _ => none

theorem protocol_ok (y : IpUp) :
    ∃ n, fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol y = ok n := by
  rcases y with u | ⟨p, pn⟩
  · rcases u with ⟨p, d⟩ | ⟨p, e⟩ <;>
      exact ⟨_, rfl⟩
  · exact ⟨p, rfl⟩

theorem udp_ne_tcp : fictionet_layer_udp.PROTOCOL ≠ fictionet_layer_tcp.PROTOCOL := by
  unfold fictionet_layer_udp.PROTOCOL fictionet_layer_tcp.PROTOCOL
  decide

theorem transportsUpper_arrive {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
    {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD}
    (up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD) (T : U64) (y : IpUp) :
    (transportsUpper tmem umem).arrive up T y =
      upper.Transports.Insts.Fictionet_stackUpper.arrive tmem umem up T y := rfl

section
variable {h₁ : List (LinkEv Q₁ A₁)} {h₂ : List (IpEv Q₂ A₂)}
  {hp : List (PairEv IpUp IpReq Unreachable TcpUp UdpUp fictionet_core.layer.NoUnit
    fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError
    fictionet_interface_datagrams_with_ports.RecvError Q₃ Q₄ X₃ X₄ Refusal)}
  {h₃ : List (TcpEv Q₃ X₃)} {h₄ : List (UdpEv Q₄ X₄)} {H : List (DrivenEv Q₃ X₃ Q₄ X₄)}

/-- The joins after IP handed `y` up to TCP, which answered `a` (taken). -/
theorem joins_first_taken
    (j : Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁ h₂ hp h₃ h₄ H)
    (y : IpUp) (hn : upRouted.protocol y = ok fictionet_layer_tcp.PROTOCOL)
    (a : fictionet_core.layer.Arrival TcpUp Unreachable) (ha : a ≠ .Held) :
    ∃ ep E, Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁
        (h₂ ++ [.up (.record y)] ++ refusalAbove (pairRefusalOf a)) (hp ++ ep)
        (h₃ ++ (.below y :: answer a)) h₄ (H ++ E) ∧ came E = [] ∧ downs E = [] := by
  have j₁ := j.ipUpFirst y hn
  cases a with
  | Done => exact ⟨_, [], by simpa [refusalAbove, pairRefusalOf, answer] using j₁, rfl, rfl⟩
  | Up x =>
    exact ⟨_, _, by simpa [refusalAbove, pairRefusalOf, answer] using j₁.firstUp (.record x),
      by simp, by simp⟩
  | Held => exact absurd rfl ha
  | Refused pu =>
    exact ⟨_, [], by
      simpa [refusalAbove, pairRefusalOf, answer, Item.lift, Item.asked] using
        j₁.firstDown (.refusal pu), rfl, rfl⟩

/-- The joins after IP handed `y` up to UDP, which answered `a` (taken). -/
theorem joins_second_taken
    (j : Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁ h₂ hp h₃ h₄ H)
    (y : IpUp) (hn : upRouted.protocol y = ok fictionet_layer_udp.PROTOCOL)
    (a : fictionet_core.layer.Arrival UdpUp Unreachable) (ha : a ≠ .Held) :
    ∃ ep E, Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁
        (h₂ ++ [.up (.record y)] ++ refusalAbove (pairRefusalOf a)) (hp ++ ep) h₃
        (h₄ ++ (.below y :: answer a)) (H ++ E) ∧ came E = [] ∧ downs E = [] := by
  have j₁ := j.ipUpSecond y hn udp_ne_tcp
  cases a with
  | Done => exact ⟨_, [], by simpa [refusalAbove, pairRefusalOf, answer] using j₁, rfl, rfl⟩
  | Up x =>
    exact ⟨_, _, by simpa [refusalAbove, pairRefusalOf, answer] using j₁.secondUp (.record x),
      by simp, by simp⟩
  | Held => exact absurd rfl ha
  | Refused pu =>
    exact ⟨_, [], by
      simpa [refusalAbove, pairRefusalOf, answer, Item.lift, Item.asked] using
        j₁.secondDown (.refusal pu), rfl, rfl⟩

end

variable {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
  {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD}
  {tcpTakes : TcpTakes M Bf Rn Rw Ow} {tcpApi : Api (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) Q₃ X₃}
  {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {rd₃ : Reading B₃ U₃ W₃ D₃ (Took IpUp Refusal) (Told TcpUp X₃ Refusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError Q₃)
      (Item IpReq Unreachable)}
  {rd₄ : Reading B₄ U₄ W₄ D₄ (Took IpUp Refusal)
      (Told UdpUp (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) Refusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError
        (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8))
      (Item IpReq Unreachable)}
  {b₃ b₄ : Nat} {bk₂ : Unreachable → IpUp → Prop}
  {u₃ : fictionet_interface_streams.tcp.TcpError → TcpUp → Prop}
  {u₄ : fictionet_interface_datagrams_with_ports.RecvError → UdpUp → Prop}
  {sz₂ : IpReq → Nat → Prop} {sz₃ sz₄ : fictionet_core.layer.NoUnit → Nat → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
    List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop}

/-- **`Transports::arrive` keeps the transports.** From the hosts related at
logs stamped at `T`, the upper's arrival of `y` at `T` returns `o`; each
transport stays related at a log stamped at `T`, what crossed its sides grown
by what it took; the device MTU is kept; a refusal holds `y`; and IP's
handing `y` up, then taking the refusal, joins it. -/
theorem upper_arrive_keeps
    (m₃ : Machines.Calls.MeetsRfc tcpTakes tcpApi r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (nh₃ : NeverHeld tcpTakes Rel₃) (nh₄ : NeverHeld (udpTakes umem) Rel₄)
    {up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    (at₃ : TcpAt tcpTakes tmem up.device_ip_mtu)
    {g₃ : List E₃} {g₄ : List E₄} {T : U64} {l₃ : List E₃} {l₄ : List E₄}
    {h₃ : List (TcpEv Q₃ X₃)} {h₄ : List (UdpEv _ _)}
    (i₃ : Rel₃ up.tcp l₃ h₃) (i₄ : Rel₄ up.udp l₄ h₄) (t₃ : Stamped r₃ g₃ T l₃)
    (t₄ : Stamped r₄ g₄ T l₄) (y : IpUp) :
    ∃ o up' l₃' l₄' e₃ e₄,
      (transportsUpper tmem umem).arrive up T y = ok (o, up') ∧
      up'.device_ip_mtu = up.device_ip_mtu ∧
      Rel₃ up'.tcp l₃' (h₃ ++ e₃) ∧ Rel₄ up'.udp l₄' (h₄ ++ e₄) ∧ Stamped r₃ g₃ T l₃' ∧
      Stamped r₄ g₄ T l₄' ∧ (∀ w, o = some w → pairBack bk₂ w y) ∧
      ∀ {h₁ : List (LinkEv Q₁ A₁)} {h₂ : List (IpEv Q₂ A₂)} {hp H},
        Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁ h₂ hp h₃ h₄ H →
        ∃ ep E, Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁
          (h₂ ++ [.up (.record y)] ++ refusalAbove o) (hp ++ ep) (h₃ ++ e₃) (h₄ ++ e₄) (H ++ E) ∧
          came E = [] ∧ downs E = [] := by
  obtain ⟨n, hn⟩ := protocol_ok y
  by_cases h6 : n = fictionet_layer_tcp.PROTOCOL
  · subst h6
    obtain ⟨a, t', run, hands, rest⟩ := m₃.arrive T y i₃
    have run' := run
    rw [at₃.arrive] at run'
    have eq : ∀ (o : Option (fictionet_core.layer.PairRefusal IpUp Unreachable)),
        o = pairRefusalOf a →
        (transportsUpper tmem umem).arrive up T y = ok (o, { up with tcp := t' }) := by
      intro o ho
      subst ho
      rw [transportsUpper_arrive, StackEffect.transports_arrive_eq, hn, bind_ok]
      simp only [↓reduceIte, run', bind_ok]
      cases a <;> rfl
    have back : ∀ w, pairRefusalOf a = some w → pairBack bk₂ w y := by
      intro w hw
      cases a with
      | Refused pu =>
        cases hw
        exact hands
      | _ => cases hw
    rcases rest with ⟨es, keep, at', on, -, -⟩ | ⟨rfl, -, -, es, keep, at', on⟩
    · have nh := nh₃ _ _ _ T y a t' i₃ run
      exact ⟨_, _, _, _, _, [], eq _ rfl, rfl, keep nh, by simpa using i₄,
        stamped_grow t₃ at' on, t₄, back, fun j => by
          simpa using joins_first_taken j y hn a nh⟩
    · exact ⟨_, _, _, _, [.offered y], [], eq _ rfl, rfl, keep, by simpa using i₄,
        stamped_grow t₃ at' on, t₄, back, fun j =>
          ⟨_, [], by simpa [refusalAbove, pairRefusalOf] using j.ipUpFirstOffered y hn, rfl, rfl⟩⟩
  by_cases h17 : n = fictionet_layer_udp.PROTOCOL
  · subst h17
    obtain ⟨a, u', run, hands, rest⟩ := m₄.arrive T y i₄
    have back : ∀ w, pairRefusalOf a = some w → pairBack bk₂ w y := by
      intro w hw
      cases a with
      | Refused pu =>
        cases hw
        exact hands
      | _ => cases hw
    have eq : ∃ tb, (transportsUpper tmem umem).arrive up T y =
        ok (pairRefusalOf a, { up with udp := u', too_big := tb }) := by
      have run' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
          umem up.udp T y = ok (a, u') := run
      rw [transportsUpper_arrive, StackEffect.transports_arrive_eq, hn, bind_ok]
      simp only [h6, ↓reduceIte, run', bind_ok]
      cases a with
      | Up fu =>
        cases fu with
        | Icmp p q te =>
          cases hs : te.control.source with
          | V4 a4 =>
            obtain ⟨tb, post⟩ := DatagramsEffect.too_big_of_total te.message false te.original_header
            have key : (do
                let v6 ← (match te.control.source with
                  | fictionet_core.addresses.Address.V4 _ => ok false
                  | fictionet_core.addresses.Address.V6 _ => ok true : Result Bool)
                let o ← fictionet_interface_datagrams.too_big_of te.message v6 te.original_header
                ok ((none : Option (fictionet_core.layer.PairRefusal IpUp Unreachable)),
                  { up with udp := u', too_big := o })) =
                ok (none, { up with udp := u', too_big := tb }) := by
              simp only [hs, bind_ok, post.run]
            exact ⟨tb, key⟩
          | V6 a6 =>
            obtain ⟨tb, post⟩ := DatagramsEffect.too_big_of_total te.message true te.original_header
            have key : (do
                let v6 ← (match te.control.source with
                  | fictionet_core.addresses.Address.V4 _ => ok false
                  | fictionet_core.addresses.Address.V6 _ => ok true : Result Bool)
                let o ← fictionet_interface_datagrams.too_big_of te.message v6 te.original_header
                ok ((none : Option (fictionet_core.layer.PairRefusal IpUp Unreachable)),
                  { up with udp := u', too_big := o })) =
                ok (none, { up with udp := u', too_big := tb }) := by
              simp only [hs, bind_ok, post.run]
            exact ⟨tb, key⟩
        | _ => exact ⟨up.too_big, rfl⟩
      | _ => exact ⟨up.too_big, rfl⟩
    obtain ⟨tb, eq⟩ := eq
    rcases rest with ⟨es, keep, at', on, -, -⟩ | ⟨rfl, -, -, es, keep, at', on⟩
    · have nh := nh₄ _ _ _ T y a u' i₄ run
      exact ⟨_, _, _, _, [], _, eq, rfl, by simpa using i₃, keep nh, t₃,
        stamped_grow t₄ at' on, back, fun j => by
          simpa using joins_second_taken j y hn a nh⟩
    · exact ⟨_, _, _, _, [], [.offered y], eq, rfl, by simpa using i₃, keep, t₃,
        stamped_grow t₄ at' on, back, fun j =>
          ⟨_, [], by
            simpa [refusalAbove, pairRefusalOf] using j.ipUpSecondOffered y hn udp_ne_tcp, rfl, rfl⟩⟩
  · refine ⟨some (.Neither y), up, l₃, l₄, [], [], ?_, rfl, by simpa using i₃, by simpa using i₄,
      t₃, t₄, fun w hw => by cases hw; rfl, fun j =>
        ⟨_, [], by simpa [refusalAbove] using j.ipUpNeither y n hn h6 h17, rfl, rfl⟩⟩
    rw [transportsUpper_arrive, StackEffect.transports_arrive_eq, hn, bind_ok]
    simp only [h6, h17, ↓reduceIte]

end StackDriven
