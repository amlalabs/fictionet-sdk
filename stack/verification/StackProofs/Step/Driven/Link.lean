import StackProofs.Lemmas.Driven.PrepareLink

/-! # The driven step `link`: `prepare_link`, whatever it answers

`net`'s `drain_link` (`net/src/iface.rs:531`) calls `Stack::prepare_link`
and stops there when the device has no transmit buffer. From a related
state the call returns and keeps the relation: the link's and IP's logs
grow by their events at the stack's time (the link's `prepare`, the pulls
of its notices and IP's arrivals of them), nothing crosses the stack's
outer sides, and the transports are as they were. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
variable {E₁ E₂ E₃ E₄ Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
variable {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Frame Refusal)
    (Told ToIp fictionet_interface_packets.LinkAnswer Refusal)
    (Asked LinkReq fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
    (Item Device Device)}
  {rd₂ : Reading B₂ U₂ W₂ D₂ (Took ToIp Refusal) (Told IpUp A₂ Refusal)
    (Asked IpReq (fictionet_core.layer.PairRefusal IpUp Unreachable) Q₂)
    (Item LinkReq fictionet_interface_packets.Taken)}
  {ipApi : Api IpState Q₂ A₂}
  {b₁ b₂ : Nat} {back : Device → Frame → Prop} {bk₁ : fictionet_interface_packets.Taken → ToIp → Prop}
  {bk₂ : Unreachable → IpUp → Prop} {sz₀ : Device → Nat → Prop} {sz₁ : LinkReq → Nat → Prop}
  {sz₂ : IpReq → Nat → Prop}
variable {Rel₁ : LinkState → List E₁ → List LinkH → Prop}
  {Rel₂ : IpState → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ → List (UdpEv Q₄ X₄) → Prop}

/-- **`prepare_link` returns** from a related state. -/
theorem link_returns
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc ipTakes ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ends : PullsEnd Rel₁) (notices : PullsNotices Rel₁) (taken : TakesNotices Rel₂)
    {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) :
    ∃ r, tx.Stack.prepare_link s.stack = ok r := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, e₁, e₂, -, -, -, -⟩ := hrel
  exact prepare_link_returns hl hi ends notices taken e₁ e₂

/-- **The step `link`.** From a related state, `prepare_link`, whatever it
answers, keeps the relation: each part's log grows by events at the clock
it reads at the stack's time, and nothing crosses the outer sides. -/
theorem link_keeps
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc ipTakes ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (lo : LinkOwn Rel₁) (io : IpOwn Rel₂) (keep : PullKeepsPlan r₁ Rel₁)
    (pads : PreparePadsNothing Rel₁)
    {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    {plan : Option tx.LinkPlan} {st' : Stack} (run : tx.Stack.prepare_link s.stack = ok (plan, st')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
      { s with stack := st' } H' ∧ Crossed .quiet H H' := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, o₁, o₂, o₃, o₄, j, own⟩ := rel_holds (r₁ := r₁) (r₂ := r₂)
    (r₃ := r₃) (r₄ := r₄) hrel s.stack.last_now
  obtain ⟨l₁', l₂', h₁', h₂', q₁, q₂, j', lk, ik, last, due, -⟩ :=
    prepare_link_keeps hl hi lo io keep pads run o₁ o₂ j
  exact ⟨H, within_of_holds q₁ q₂ o₃ o₄ j'
    (own_of_keeps (s' := { s with stack := st' }) own lk ik last rfl due), rfl, rfl⟩

end StackDriven
