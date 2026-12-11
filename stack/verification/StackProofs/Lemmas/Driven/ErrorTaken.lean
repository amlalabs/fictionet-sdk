import StackProofs.Lemmas.Driven.Hyps
import StackProofs.Lemmas.Driven.Api
import StackProofs.Effect.Ingress.ErrorTaken
import StackProofs.Effect.Transports.TooBigTaken

/-! # `error_taken`: IP learns the path a transport took

After the upper took an ICMP error, `error_taken` asks it what path the
error reports too small (`Transports::too_big_taken`: TCP's
`take_too_big`, else the one UDP kept) and, if one, tells IP
(`Ip::path_too_big`, a call of IP's API: bridge I2).

* `too_big_taken_keeps`: the ask returns, keeps TCP's relation (bridge T2),
  UDP and the device MTU.
* `error_taken_keeps`: from IP related at a log stamped at `T`, the whole
  returns, IP's log grown by the API call's events (or nothing), the call
  and its answer in IP's log alone (`Joins.ipCall`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
  {E₂ E₃ Q₁ A₁ Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type} {B₂ U₂ W₂ D₂ : Type}
  {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
  {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD}

/-- **The upper's ask.** From TCP related, `too_big_taken` returns; TCP stays
related at the same log, UDP and the device MTU are kept. -/
theorem too_big_taken_keeps {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ →
      List (TcpEv Q₃ X₃) → Prop}
    (tb₂ : TakeTooBigKeeps tmem Rel₃) {up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD}
    {l₃ : List E₃} {h₃ : List (TcpEv Q₃ X₃)} (i₃ : Rel₃ up.tcp l₃ h₃) :
    ∃ o up', (transportsUpper tmem umem).too_big_taken up = ok (o, up') ∧
      up'.device_ip_mtu = up.device_ip_mtu ∧ up'.udp = up.udp ∧ Rel₃ up'.tcp l₃ h₃ := by
  obtain ⟨o, t', run, i₃'⟩ := tb₂ _ _ _ i₃
  have e : (transportsUpper tmem umem).too_big_taken up =
      upper.Transports.Insts.Fictionet_stackUpper.too_big_taken tmem umem up := rfl
  rw [e, StackEffect.Transports.too_big_taken_eq, run, bind_ok]
  cases o with
  | none => exact ⟨_, _, rfl, rfl, rfl, i₃'⟩
  | some t => exact ⟨_, _, rfl, rfl, rfl, i₃'⟩

variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
  {rd₂ : Reading B₂ U₂ W₂ D₂ (Took ToIp Refusal) (Told IpUp A₂ Refusal)
      (Asked IpReq (fictionet_core.layer.PairRefusal IpUp Unreachable) Q₂)
      (Item LinkReq fictionet_interface_packets.Taken)}
  {ipApi : Api (IpState R MB) Q₂ A₂} {b₂ : Nat} {bk₁ : fictionet_interface_packets.Taken → ToIp → Prop}
  {bk₂ : Unreachable → IpUp → Prop} {sz₁ : LinkReq → Nat → Prop} {sz₂ : IpReq → Nat → Prop}
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}

/-- IP's `path_too_big` at `T`, as the API call: returns, keeps IP related,
its log grown by events at its clock at `T`. -/
theorem path_too_big_keeps
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ptb : PathTooBigCall ipApi) {ip : (IpState R MB)} {g₂ l₂ : List E₂} {T : U64}
    {h₂ : List (IpEv Q₂ A₂)} (i₂ : Rel₂ ip l₂ h₂) (t₂ : Stamped r₂ g₂ T l₂)
    (t : fictionet_interface_datagrams.TooBig) :
    ∃ ip' l₂', fictionet_layer_ip.Ip.path_too_big (StackEffect.stackMem R MB) ip T t = ok ip' ∧
      Rel₂ ip' l₂' (h₂ ++ [.above (.call (ptb.q t)), .up (.answer (ptb.x t))]) ∧
      Stamped r₂ g₂ T l₂' := by
  obtain ⟨x, ip'', es, run, i₂', at', on⟩ := m₂.call T (ptb.q t) (ptb.admits ip t) i₂
  rw [ptb.call] at run
  obtain ⟨ip', hp, hk⟩ := bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
  exact ⟨ip', l₂ ++ es, hp, i₂', stamped_grow t₂ at' on⟩

/-- **`error_taken` keeps the relation.** From IP related at a log stamped
at `T` and TCP related, `error_taken` at `T` returns; IP's log grows by the
path call's events (or none), its calls in IP's log alone; TCP stays related
at the same log; UDP and the device MTU are kept. -/
theorem error_taken_keeps
    (m₂ : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ptb : PathTooBigCall ipApi) (ko : (IpKeepsOwn R MB))
    {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
    (tb₂ : TakeTooBigKeeps tmem Rel₃) {ip : (IpState R MB)}
    {up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} {g₂ l₂ : List E₂} {T : U64}
    {h₂ : List (IpEv Q₂ A₂)} {l₃ : List E₃} {h₃ : List (TcpEv Q₃ X₃)}
    (i₂ : Rel₂ ip l₂ h₂) (t₂ : Stamped r₂ g₂ T l₂) (i₃ : Rel₃ up.tcp l₃ h₃) :
    ∃ ip' up' l₂' e₂, error_taken (transportsUpper tmem umem) ip up T = ok (ip', up') ∧
      up'.device_ip_mtu = up.device_ip_mtu ∧ up'.udp = up.udp ∧ Rel₃ up'.tcp l₃ h₃ ∧
      Rel₂ ip' l₂' (h₂ ++ e₂) ∧ Stamped r₂ g₂ T l₂' ∧ IpOwnKept ip ip' T ∧
      ∀ {h₁ : List (LinkEv Q₁ A₁)} {h₂' : List (IpEv Q₂ A₂)} {hp : List (PairLog Q₃ X₃ Q₄ X₄)}
        {h₃' : List (TcpEv Q₃ X₃)} {h₄ : List (UdpEv Q₄ X₄)} {H : List (DrivenEv Q₃ X₃ Q₄ X₄)},
        DJoins h₁ h₂' hp h₃' h₄ H → DJoins h₁ (h₂' ++ e₂) hp h₃' h₄ H := by
  obtain ⟨o, up', tbr, emtu, eudp, i₃'⟩ := too_big_taken_keeps (umem := umem) tb₂ i₃
  cases o with
  | none =>
    refine ⟨ip, up', l₂, [], StackEffect.error_taken_none _ ip up up' T tbr, emtu, eudp, i₃',
      by simpa using i₂, t₂, IpOwnKept.refl ip T, fun j => by simpa using j⟩
  | some t =>
    obtain ⟨ip', l₂', ptbr, i₂', t₂'⟩ := path_too_big_keeps m₂ ptb i₂ t₂ t
    exact ⟨ip', up', l₂', _, StackEffect.error_taken_some _ ip ip' up up' T t tbr ptbr, emtu,
      eudp, i₃', i₂', t₂', ko.path_too_big _ _ _ _ ptbr, fun j => j.ipCall _ _⟩

/-- `error_taken` keeps what `Own` reads of IP. -/
theorem error_taken_own (ko : (IpKeepsOwn R MB)) {ip ip' : (IpState R MB)}
    {up up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} {T : U64}
    (h : error_taken (transportsUpper tmem umem) ip up T = ok (ip', up')) : IpOwnKept ip ip' T := by
  unfold error_taken at h
  obtain ⟨⟨o, up₁⟩, tbr, rest⟩ := bind_ok_inv h
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
    exact IpOwnKept.refl ip T
  | some t =>
    obtain ⟨ip₁, hp, hk⟩ := bind_ok_inv rest
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
    exact ko.path_too_big _ _ _ _ hp

end StackDriven
